# formalize

`formalize` takes a complexity result of a paper, such as “this problem is
NP-complete”, to a Lean theorem checked against the library, in three
stages. Each stage is one session of a coding agent in a directory of its
own, followed by a check that does not depend on what the session says.

1. **Problem.** A session reads the paper and defines the problem with
   Mathlib only: the instances, their size, and the yes-instances. It states
   nothing about complexity. A person then reads this file against the paper.
2. **Statement.** A session states the result with the library: a
   vocabulary, the problem on finite structures, a first-order
   well-formedness condition, an encoder and a decoder between instances and
   structures, with the proofs that they are faithful. The claim itself is
   not the session's to choose: the person gives it, and the check compares.
3. **Proof.** A session proves the statement, or stops with a report that
   says why it could not.

What is trusted at the end is the Lean kernel, the library's definitions of
the complexity classes, the problem file that a person read, and the linter
described below. The statement and the proof are checked, not trusted.

## Requirements

- This library, built (`lake exe cache get && lake build` in its checkout).
  The tool reads the checkout that contains it; set `FORMALIZE_LIBRARY` for
  another one.
- Python 3.8 or later, `bash`, `sha256sum`, and `pdftotext` (or a `.txt`
  file beside each PDF).
- A coding agent that can be run without interaction in a directory. The
  default command is that of Claude Code; `FORMALIZE_AGENT` replaces it (see
  “Sessions” below).

## A complete example

```
formalize new vc --paper karp.pdf \
    --result "Theorem 3, item 5: NODE COVER is NP-complete"
formalize problem vc
# read vc/problem/Problem.lean and Problem.NOTES.md against the paper
formalize accept vc --by "A. Reader"
formalize statement vc --claim NP.Complete
formalize proof vc
formalize status vc
```

`formalize proof` ends in one of three ways: the proof passes its check;
the session left `REPORT.md`; or neither, which is a failed session.

## What each stage produces

A project is a directory. Each run has a subdirectory, a Lake project whose
dependencies are paths into the library's checkout, so that nothing is
downloaded.

| Stage | Directory | The session writes | Frozen for the session |
|---|---|---|---|
| 1 | `problem/` | `Problem.lean`, `Problem.NOTES.md` | |
| 2 | `statement/` | `Spec.lean`, `Spec.NOTES.md` | the problem file, `Coding.lean` |
| 3 | `proof/` | `Proof.lean`, `Proof/*.lean` | the problem file, the statement, `Coding.lean` |

Every run directory has `PROMPT.txt`, the paper in `paper/`, and
`scripts/check.sh`, which the session runs to know that it is done. A second
run of a stage is `problem-2/`, `statement-2/`, and so on. `formalize.json`
records what was run, when, with which command, and how each run ended;
`logs/` has the output of each session and of each check, and `seals/` the
hashes described under “The checks”.

## The claim

`--variant` (of `formalize new`) says what kind of problem the result is
about, and `--claim`, or `--mem` and `--hard` (of `formalize statement`),
what the paper claims of it, in the library's terms. The check of stage 2
requires `MainStatement` to be, by `rfl`, the term of this table with the
entries filled in.

| Variant | For | `MainStatement` |
|---|---|---|
| `plain` | a decision problem | `C (wellFormed ⊓ problem)` |
| `bounds` | an upper and a lower bound that do not meet | `(wellFormed ⊓ problem) ∈ M ∧ H (wellFormed ⊓ problem)` |
| `promise` | a problem under a promise on the inputs | some problem agreeing with it on the promise is in `M`, and every such problem satisfies `H` |
| `data` | completeness in data complexity | `(∀ q, (wellFormed q ⊓ problem q) ∈ M) ∧ ∃ q, H (wellFormed q ⊓ problem q)` |
| `dataall` | a claim for every value of a fixed part | `∀ q, C (wellFormed q ⊓ problem q)` |
| `datahard` | hardness for some value of a fixed part | `∃ q, C (wellFormed q ⊓ problem q)` |
| `casehard` | hardness in each of several cases | `∀ c, ∃ q, caseOf q = c ∧ C (wellFormed q ⊓ problem q)` |
| `datacase` | completeness in data complexity, in each case | membership for every `q`, hardness for some `q` of each case |
| `count` | a counting problem | `C (problem.restrict wfSentence)` |
| `countall` | a counting problem, for every value of a fixed part | `∀ q, C ((problem q).restrict (wfSentence q))` |
| `countcase` | a counting problem, in each of several cases | `∀ c, ∃ q, caseOf q = c ∧ C (…)` |

`C` is a predicate of the library on a problem: `NP.Hard`, `NP.Complete`,
`coNP.Complete`, `PSPACE.Complete`, `EXPTIME.Hard`, and so on; for a level
of the polynomial hierarchy, `ComplexityClass.Hard (PiP 2)` and its
analogues; for an undecidable problem, `RE.Hard` or `coRE.Hard`; for a
counting problem, `SharpP.OneCallHard` or `SharpP.OneCallComplete`. `M` is a
class (`NL`, `PTIME`, …) and `H` a hardness predicate (`NL.Hard`, …). In the
variants with a fixed part, `q` ranges over `Problem.Param`, typically a
query, and `c` over `Problem.Case`.

Choosing the variant and the claim is a judgment on the paper, and it is the
person's: a session that is asked to state a result tends to state what it
can prove.

## The checks

`scripts/check.sh` of a run directory, in the three stages:

- the frozen files have the hashes recorded when the directory was created;
- the project builds;
- the declarations asked for exist with the types asked for, the encoder and
  the decoder are computable definitions, and `MainStatement` is the
  dictated term;
- nothing depends on `sorry` or on an axiom other than `propext`,
  `Classical.choice`, and `Quot.sound`;
- in stage 1, the problem file imports Mathlib only;
- in stage 2, the claim resolves to declarations of the library and not of
  the statement file, and the linter flags nothing on the side that the
  claim needs.

A session could edit `scripts/check.sh`. So the tool records the hashes of
the scripts, of the prompt, and of the Lake files in `seals/` when it
creates a run directory, outside that directory, and its own verdict comes
from `formalize check`: it compares them, copies the run directory without
its build, and runs the check in the copy. `formalize problem`, `statement`,
and `proof` do this after their session. The verdict is `passed`, `report`
(the check does not pass and the session left `REPORT.md`), `failed`, or
`invalid` (a sealed file was changed).

## Polynomial-time encoders and decoders

The theorem of stage 3 is about the problem on structures. It says something
about the instances only if the decoder, for hardness, or the encoder, for
membership, is computable in polynomial time, and Lean cannot state that of
a definition. `checks/CodingLint.lean` is a linter that traverses what the
two definitions compute with, and flags every place where polynomial time
does not follow from the form of the definitions: an iteration whose bound
is not polynomial in the size, an enumeration of functions or of subsets, a
recursion or a fold in which a value may double, a library function that is
not on its list of known ones. Its rules are at the top of that file.

Two means are provided for what it does not accept on its own, both with
proofs: recursion on a budget (`checks/Coding.lean`), where every call
spends one unit of a counter, and theorems of the namespace `Spec.Bound`
that bound a number by a polynomial in the size.

For a claim about a class within polynomial time (hardness for `LOGSPACE`,
`NL`, or `PTIME`, membership in `LOGSPACE` or `NL`), polynomial time is too
coarse: the side concerned has to run in logarithmic space. The tool then
runs the linter in a stricter mode, described at the end of the same text,
in which a recursion or a fold keeps only values of bounded size, counters,
and positions in its arguments, and recursion on a budget is flagged.

A pass is not a proof of a running time. It places the two definitions in a
fragment for which polynomial time follows from an argument made once, and
it rests on the list of known functions. `tests/lint/run` runs the linter on
small encoders and decoders that it must accept or flag; run it after any
change to the linter or to its list, and
`CASES=space CODING_LINT_SPACE=1 tests/lint/run` for the stricter mode.

## After a report

A proof session that stops writes `REPORT.md`, which says which of these it
found: the statement is false as formalized although the paper's result
holds; the paper's result is false; the paper's proof has an error or a gap
that it could not repair; the library lacks something; or it is stuck. A
claim that something is false comes with a counterexample where one exists,
and says whether it was checked in Lean.

The report is to be read by a person. When it names a fault in the
statement, `formalize revise DIR --by NAME` starts another statement
session, which receives the rejected statement and the report, and
`formalize proof` then runs on the new statement. When the report names no
fault and the session only gave up, `formalize proof DIR --again` starts
another proof session on the same statement.

## Sessions

A session is the command of `FORMALIZE_AGENT`, run by `bash` in the run
directory with no input; its output goes to `logs/`. While it runs, the tool
prints what the agent says and the commands it runs, shortened (every line of
the output for an agent other than the default one); `FORMALIZE_QUIET=1`
turns this off, and `formalize watch DIR` shows the same from another
terminal. After five minutes without output it says what the session's
processes are doing: a build that uses the CPU, or nothing, which means that
the session waits on the agent's service.

The agent runs shell commands, and an interactive shell configuration can
stall them: an alias of `rm` to `rm -i` waits for an answer that never
comes. The tool starts the session with `SHELL=/bin/bash` (`FORMALIZE_SHELL`
for another shell), which keeps the configuration of another interactive
shell out; if your `bash` configuration has such aliases too, start the
tool from an environment without them.

A session may take hours. A machine that goes to sleep stalls it, and it
resumes on wake-up unless the connection was lost meanwhile; on Linux,
`systemd-inhibit --what=sleep:idle formalize proof DIR` keeps the machine
awake for the duration of the command. The default is

```
claude -p "$(cat PROMPT.txt)" --model claude-opus-5-5 --effort high \
  --tools Bash,Read,Write,Edit,Glob,Grep --allowedTools Bash,Read,Write,Edit,Glob,Grep \
  --disable-slash-commands --strict-mcp-config --output-format stream-json --verbose
```

This command is a default, not a requirement of the tool: another model, a
higher effort, or more tools, such as access to the web, are a matter of
replacing it.

The tool does not restrict what a session can reach: it runs the command
as you, with your access to files and to the network. This does not affect
what a result means. Whatever a session reads, the statement is the dictated
one, the proof is checked by Lean, and the check is the tool's and not the
session's (see “The checks”). Two reasons to wrap the command all the same:

- safety: an agent that runs commands without asking can change files
  outside its run directory. Giving it write access to that directory only,
  and read access to the library, is enough for its task;
- measurement: to know what an agent can do from the paper alone, a session
  must not see earlier attempts at the same result, in this project or
  elsewhere.

Sessions vary. Two sessions with the same prompt and the same files may end
differently, one with a long proof and the other with a report after a few
minutes that judges the proof too long to attempt. `--again` starts another
session of a stage, and the record keeps all of them. A report is not
evidence that a proof does not exist.

## Commands

| Command | Does |
|---|---|
| `new DIR --paper P [--full F] --result TEXT [--variant V]` | creates a project; `TEXT` names the result as the paper does, with its statement. `P` is the reference: the problem and the claim are those of `P`. `F`, a full version of the same paper, is given to the sessions for its definitions and proofs |
| `problem DIR` | stage 1 |
| `accept DIR --by NAME [--note TEXT]` | records that a person accepts the problem file; stage 2 requires it, for the files as they are then |
| `statement DIR --claim C` or `--mem M --hard H` | stage 2 |
| `proof DIR` | stage 3, on the last statement that passes |
| `revise DIR --by NAME [--note TEXT]` | after a report: another statement session |
| `check DIR [STAGE]` | the checks again, each in a fresh copy |
| `discard DIR RUN [--note TEXT]` | removes a run (its directory, its seal, its logs); the record keeps that it existed, and its name is not used again. Refused while later runs were made from it |
| `watch DIR` | follows the session of the last run, from another terminal |
| `status DIR` | the runs and how they ended |

`problem`, `statement`, and `proof` take `--again` for another session
where one exists. The four commands that start a session take two options
that add to its prompt, both recorded with the run:

- `--hint TEXT`: a note of yours, for instance the problem to reduce from, a
  lemma of the library that applies, or a point of the paper to follow;
- `--persist`: an instruction not to stop because the work is long. Every
  prompt allows a session to stop when it is stuck, and a session may use
  this after a few minutes, on an estimate of the length of the proof. With
  `--persist` it is told that such an estimate is not a reason to stop. The
  cost: on a result that is out of reach, a session may take hours to give
  up, where it would have taken minutes.
