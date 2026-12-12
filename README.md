# DescriptiveComplexity

[![CI](https://github.com/PierreSenellart/descriptive-complexity/actions/workflows/ci.yml/badge.svg?branch=master)](https://github.com/PierreSenellart/descriptive-complexity/actions/workflows/ci.yml)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-blue)](https://github.com/leanprover-community/mathlib4/releases/tag/v4.36.0)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.21678423-007ec6)](https://doi.org/10.5281/zenodo.21678423)
[![arXiv](https://img.shields.io/badge/arXiv-2609.18261-b31b1b)](https://arxiv.org/abs/2609.18261)
[![Lax archive](https://img.shields.io/badge/Lax_archive-registered-555)](#lax-archive)
[![Archived in Software Heritage](https://archive.softwareheritage.org/badge/origin/https://github.com/PierreSenellart/descriptive-complexity/)](https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/PierreSenellart/descriptive-complexity)

A Lean 4 library for descriptive complexity on top of Mathlib's `ModelTheory`,
in the style of Immerman (*Descriptive Complexity*, ch. 3). It rests on four
notions: a decision problem is an isomorphism-invariant predicate on finite
structures; a complexity class is defined by its logical characterization;
membership is shown by a definability witness; hardness is shown by a
first-order reduction from a known hard problem. No machine model is needed
for any of them, and a witness together with a reduction is a `Complete`
theorem. All declarations live in the `DescriptiveComplexity` namespace.

Complexity theory is essentially absent from general-purpose proof assistant
libraries because
its classical proofs are anchored to a machine model under resource bounds,
and such models resist mechanization: even once Cook–Levin is proved against
one, each further completeness result needs a proof that its reduction runs
within bounded resources. Descriptive complexity sidesteps this. Most
classical hardness reductions are first-order expressible, and a first-order
reduction is a Karp reduction, strictly weaker than the general one, so
hardness proved through it is the stronger statement; and it needs only
first-order logic, which Mathlib already has.

## Three layers

* **Problems and reductions.** A decision problem over a vocabulary is an
  isomorphism-invariant predicate on its structures; finiteness is a
  hypothesis of the theorems, not part of the semantics. A reduction is a
  tagged `dim`-dimensional first-order interpretation with a proof that it
  preserves the answer on finite nonempty structures. Tags supply the disjoint
  copies that textbook reductions take from an order, so the plain `≤ᶠᵒ` is
  order-free; `≤ᶠᵒ[≤]` may use a linear order, for gadgets that lay numbers
  along it, and the relativized `≤ʳᶠᵒ[≤]` also cuts the output universe down by
  domain formulas, for spanning problems. All three compose. Concrete instance
  types enter through a bundled `Encoding`, which requires polynomial size
  bounds in both directions; a computable `Decoding` reads well-formed
  structures back, so that hardness can be restricted to non-junk instances.
* **Complexity classes.** A class is built from a membership predicate by
  `ComplexityClass.ofMem`, against a proof that membership travels backward
  along reductions: a pullback lemma of the class's logic, one per logic,
  turning a relation variable over the output universe into a block of
  relation variables over the input, one per assignment of tags. The rewriting
  is atom by atom, so it preserves the Horn and Krom fragments: PTIME and NL
  close without leaving their logics. Hardness is then cofinality, and
  completeness the pair of a witness and a reduction. The degree `below Q₀` of
  a fixed problem is a class too, which expresses “GI-complete” without any
  logic.
* **Machines.** Machine models are theorems here, not definitions (see the
  table below). No machine is a Lean type: a machine is data in an instance of
  an acceptance problem, and its budget is a count of universe elements, the
  polynomial coming from the dimension of the reduction that built the
  instance.

## Results

* Cook–Levin, without a machine model (`SAT_NP_complete`) and in its textbook
  form (`SAT_complete_for_ntmAccept`), and all of Karp's 21 problems. Hardness
  enters the NP catalog once, at ∃SO → SAT (`sat_hard_of_sigmaSODefinable`);
  every other problem inherits it by composing reductions, membership being a
  separate definability witness per problem.
* Relations between classes, proved inside the logic rather than by machine
  simulation: the Immerman–Vardi theorem (`lfpDefinable_iff_mem_PTIME`), via
  Grädel's SO-Horn = FO(LFP); FO(PFP) = SO(TC) (`pfpDefinable_iff_mem_PSPACE`);
  NL = coNL by inductive counting (`NL_eq_coNL`), and `PSPACE_eq_coPSPACE`;
  NL = UL by isolating shortest paths (`UL_eq_NL`);
  each exponential class as the one below read over an exponential expansion
  (`PSPACE_eq_NL_exp` and its siblings); and the Abiteboul–Vianu theorem
  (`ifpDefinableFree_eq_pfpDefinableFree_iff_ptime_eq_pspace`).
* Machine bridges: a problem is in the library's NP (resp. PTIME) exactly when
  it ordered-FO-reduces to acceptance by a nondeterministic (resp.
  deterministic) polynomial-time Turing machine (`mem_NP_iff_le_ntmAccept`,
  `mem_PTIME_iff_le_dtmAccept`); the other classes are matched against their
  machines in the table below.
* String encodings, for NP and PTIME: over a vocabulary with finitely many
  symbols, a problem is in the library's NP (resp. PTIME) exactly when the
  language of the binary encodings of its yes-instances has certificates checked
  (resp. is decided) by a polynomial-time Mathlib `Turing.FinTM2`
  (`Strings.mem_NP_iff_languageInNP`, `Strings.mem_PTIME_iff_inP`). The logical
  half is proved here outright (`Strings.mem_NP_iff_definable`,
  `Strings.mem_PTIME_iff_definable`), against the definitions of Szymon
  Toruńczyk's Lax entries for Fagin's theorem and the Immerman–Vardi theorem,
  whose capture theorems are hypotheses of the machine half.
* Counting: `#P` as the number of witnesses of an ∃SO sentence, with #SAT
  *parsimoniously* complete for it (`sharpSat_sharpP_parsimoniousComplete`), a
  stronger statement than the Turing completeness of the literature; under
  one-call reductions, the permanent (`sharpCycleCover_sharpP_oneCallComplete`,
  Valiant's theorem) and query evaluation over probabilistic databases; these
  problems are complete for #P under truth-table reductions, which call their
  target several times, in parallel, (`OneCallComplete.truthTableComplete`).
  Counting the linear extensions of a partial order, which no parsimonious
  reduction is expected to reach, is complete under these reductions
  (`sharpLinearExtensions_sharpP_truthTableComplete`, the theorem of
  Brightwell and Winkler), by a reduction from the permanent.
  FP is
  defined by the quantitative logic of Arenas, Muñoz and Riveros, with its own
  complete problems, and is inside `#P` (`FP_subset_sharpP`). Both classes have
  their machine bridge. Above them is FPSPACE, defined by second-order sums
  and products over a partial fixed point; PSPACE is exactly its nonzero
  problems (`mem_PSPACE_iff_exists_FPSPACE_support`), as PTIME is for FP and
  NP for `#P`.
* Lower bounds, none of them conditional on a complexity assumption:
  Ehrenfeucht–Fraïssé games on finite structures, and the inexpressibility of
  EVEN even when the sentence is given a linear order (`even_not_foDefinable`),
  whence `FO ⊊ FO(TC)` (`exists_tcDefinable_not_foDefinable`) and, since EVEN is
  definable once formulas may add ranks, `FO(≤) ⊊ AC⁰`
  (`exists_ac0Definable_not_foDefinable`). The same problem shows, by the
  `k`-pebble game, that order-free FO(IFP) does not capture PTIME
  (`exists_mem_PTIME_not_ifpDefinableFree`), so the linear order in the capture
  theorems cannot be dropped.
* First-order reductions are strictly weaker than the logarithmic-space ones,
  already at the deterministic many-one notion
  (`exists_dtcReduction_not_orderedReduction`); completeness under the weaker
  reduction is the stronger statement.
* AC⁰ is read here as the logic `FO(≤, +, ×)`; no circuit model is involved. It
  is proved to sit inside L (`ac0Definable_mem_LOGSPACE`), and to equal both
  `FO(≤, BIT)` and its machine model, logarithmic time with constantly many
  alternations (`ac0Definable_iff_ltDecidable`, both halves of Immerman's
  Thm 1.17), i.e., the logarithmic-time hierarchy rather than ALOGTIME.

## Complexity classes and complete problems

Each problem listed is proved complete for its class: both a member, and hard
for it under FO reductions.

The classes and the logics that define them, with the inclusions proved
between them (an arrow goes from a class to a larger one; inclusions that
follow by composing arrows are not drawn, and no arrow is claimed strict;
classes proved equal share a box, LH being the logarithmic-time hierarchy):

```mermaid
%%{init: {"flowchart": {"wrappingWidth": 360}}}%%
flowchart BT
  AC0["<b>AC⁰</b> = LH<br/>FO(≤, +, ×) = FO(≤, BIT)"]
  L["<b>L</b> = coL<br/>FO(≤, DTC)"]
  NL["<b>NL</b> = coNL = UL<br/>SO-Krom(≤) = FO(≤, TC)"]
  P["<b>PTIME</b> = Σ₀ᵖ = Π₀ᵖ<br/>SO-Horn(≤) = FO(≤, LFP)"]
  UP["<b>UP</b><br/>∃SO, at most one witness"]
  NP["<b>NP</b> = Σ₁ᵖ<br/>∃SO"]
  coNP["<b>coNP</b> = Π₁ᵖ<br/>∀SO"]
  DP["<b>DP</b><br/>Σ₁¹ ∧ Π₁¹"]
  Sk["<b>Σₖᵖ</b>, k ≥ 2<br/>Σₖ¹"]
  Pk["<b>Πₖᵖ</b>, k ≥ 2<br/>Πₖ¹"]
  PH["<b>PH</b><br/>SO"]
  ParP["<b>⊕P</b> = co⊕P = Mod₂P<br/>∃SO, odd number of witnesses"]
  ModP["<b>Mod<sub>k</sub>P</b>, k ≥ 3<br/>∃SO, number of witnesses<br/>not a multiple of k"]
  PP["<b>PP</b> = coPP<br/>two ∃SO sentences,<br/>more witnesses of the first"]
  CeqP["<b>C₌P</b><br/>two ∃SO sentences,<br/>as many witnesses of each"]
  PSPACE["<b>PSPACE</b> = NPSPACE = coPSPACE<br/>SO(TC) = FO(≤, PFP)"]
  EXP["<b>EXPTIME</b> = coEXPTIME<br/>SO(LFP)"]
  NEXP["<b>NEXPTIME</b><br/>∃SO[new, exp]"]
  coNEXP["<b>coNEXPTIME</b><br/>complement in ∃SO[new, exp]"]
  EXPSPACE["<b>EXPSPACE</b> = coEXPSPACE<br/>SO(PFP)"]
  R["<b>R</b> = co-R<br/>∃SO[new], and the complement too"]
  RE["<b>RE</b><br/>∃SO[new]"]
  coRE["<b>co-RE</b><br/>complement in ∃SO[new]"]

  AC0 --> L --> NL --> P
  P --> UP & coNP
  UP --> NP & ParP & ModP & CeqP
  NP & coNP --> DP
  CeqP --> PP
  coNP --> CeqP
  DP --> Sk & Pk
  Sk & Pk --> PH
  PH & PP & ParP & ModP --> PSPACE
  PSPACE --> EXP
  EXP --> NEXP & coNEXP
  NEXP & coNEXP --> EXPSPACE
  EXPSPACE --> R
  R --> RE & coRE

  FP(["<b>FP</b><br/>QFO(LFP)"])
  SharpP(["<b>#P</b><br/>number of witnesses of ∃SO = ΣQSO(FO)"])
  FP --> SharpP
  P -- "count ≠ 0" --- FP
  NP -- "count ≠ 0" --- SharpP
  coNP -- "count = 0" --- SharpP
  FPSPACE(["<b>FPSPACE</b><br/>QSO(PFP)"])
  SharpP --> FPSPACE
  FPSPACE -- "count ≠ 0" --- PSPACE
  DP --> PP
  SharpPT(["<b>#P under ≤ᵗᵗ</b><br/>closure under FO truth-table reductions"])
  SharpP --> SharpPT
  linkStyle 30,31,32,34 stroke:#9a7b1f,color:#9a7b1f
  classDef fo fill:#cfe2f3,stroke:#3d6a99,color:#000
  classDef so fill:#d9ead3,stroke:#4f7a43,color:#000
  classDef cnt fill:#fff2cc,stroke:#9a7b1f,color:#000
  classDef op fill:#fce5cd,stroke:#a8642a,color:#000
  classDef inv fill:#d9d2e9,stroke:#5f4b8b,color:#000
  class AC0,L,NL,P fo
  class NP,coNP,DP,Sk,Pk,PH so
  class UP,ParP,ModP,PP,CeqP,FP,SharpP,SharpPT,FPSPACE cnt
  class PSPACE,EXP,EXPSPACE op
  class NEXP,coNEXP,R,RE,coRE inv
  style AC0 stroke-dasharray: 5 5
```

The colors follow the kind of logic: first-order logic over an order, with
arithmetic or an operator (blue); second-order quantifier prefixes (green);
counting, of the witnesses of second-order sentences or by a quantitative
logic (yellow); second-order logic with an operator (orange); and value
invention, i.e., second-order quantification over new elements (purple).
The rounded classes are classes of counting problems, so no inclusion
relates them to the others, only to each other: a line in the color of the
counting boxes, which is not an inclusion, joins a counting class to the class
of the problems asking whether one of its counts is nonzero, or zero.
The dashed box is not a class of the library but a definability notion: its
arithmetic is a function of the order, so it is not known here to be closed
under first-order reductions, and nothing is proved hard for it.

| Complexity class | Logical characterization | Machine model | Problems proved complete |
| --- | --- | --- | --- |
| **L** = LOGSPACE | FO(≤, DTC) | deterministic two-way `k`-head automaton | REACHd · UNREACHd |
| **NL** = UL | SO-Krom(≤); equivalently FO(≤, TC), or FO(≤, TC) with at most one accepting run | two-way `k`-head automaton | REACH · UNREACH · 2SAT |
| **PTIME** = Σ₀ᵖ = Π₀ᵖ | SO-Horn(≤); equivalently FO(≤, LFP) or FO(≤, IFP) | deterministic polynomial-time Turing machine | HORN-SAT · CVP (circuit value) · GAME (alternating reachability) · acceptance by a deterministic polynomial-time Turing machine |
| **NP** = Σ₁ᵖ | ∃SO; equivalently ∃SO[new, d], value invention bounded by the instance's `d`-tuples | nondeterministic polynomial-time Turing machine | **SAT-family:** SAT · 3SAT · NAE-SAT · NAE-3SAT · 1-in-SAT<br>**Coloring:** 3-Colorability · `k`-Colorability (`k ≥ 3`) · Chromatic Number · Clique Cover<br>**Cliques & subgraphs:** Clique · Independent Set · Vertex Cover · Subgraph Isomorphism<br>**Sets & hypergraphs:** Set Cover · Hitting Set · Set Packing · Exact Cover · Set Splitting · Dominating Set · 3-Dimensional Matching<br>**Graphs:** Feedback Vertex Set · Feedback Arc Set · Steiner Tree (node- & edge-weighted) · Max Cut · Hamilton Circuit (directed & undirected)<br>**Numbers (in binary):** Knapsack · Partition · 0-1 Integer Programming · Job Sequencing<br>**Machines:** acceptance by a nondeterministic polynomial-time Turing machine |
| **coNP** = Π₁ᵖ | ∀SO | the same machine, accepting when *every* run does | TAUT · 3-DNF-TAUT · 3-UNSAT · acceptance by such a machine |
| **DP** | a Σ₁ and a Π₁ sentence conjoined | – | SAT-UNSAT |
| **Σₖᵖ** (`k ≥ 1`) | Σₖ¹: `k` alternating second-order quantifier blocks, existential first | alternating polynomial-time Turing machine, `k` blocks, existential first | `QBF k` (quantified Boolean formulas, `k` blocks) · acceptance by such a machine |
| **Πₖᵖ** (`k ≥ 1`) | Πₖ¹: `k` alternating second-order quantifier blocks, universal first | the same machine, universal first | `QBF∀ k` (universal-first, `k` blocks) · acceptance by such a machine |
| **PH** | SO | – | – |
| **PSPACE** | SO(TC); equivalently FO(≤, PFP) | polynomial-space Turing machine, deterministic or not | SUCCINCT-REACH · QSAT · acceptance by a space-bounded Turing machine (deterministic & not) |
| **EXPTIME** | SO(LFP), i.e., PTIME read over an exponential expansion; equivalently SO-GAME, a second-order alternating game | alternating polynomial-space Turing machine | acceptance by such a machine (`APSPACE = EXPTIME`) |
| **NEXPTIME** | ∃SO over an exponential expansion (NP read there); equivalently ∃SO[new, exp], value invention bounded exponentially | wide machine, clocked | acceptance by such a machine within its clock · tiling a wide square (the `2ⁿ × 2ⁿ` tiling) |
| **EXPSPACE** | SO(PFP), i.e., PSPACE read over an exponential expansion | wide machine, space-bounded | acceptance by such a machine in bounded space (deterministic & not) · tiling a wide corridor (width `2ⁿ`, unbounded height) |
| **RE** | ∃SO[new] (∃SO with value invention, unbounded) | Turing machine, no step or space bound | FINSAT (Trakhtenbrot's theorem) · CODEHALT · HALT · PCP (Post's correspondence problem) · HILBERT10 (Hilbert's tenth problem) |
| **the degree of a problem** – `below Q₀`, e.g., **GI** | none: a downward closure under FO reductions rather than a logic | – | for GI: Graph Isomorphism · Digraph Isomorphism · DAG Isomorphism |

Two of the models are named rather than described: both head automata walk a
linear order of the universe, and a *wide* machine carries its control in the
instance while its tape is addressed by an exponential expansion of it. Each
entry of the machine column is an equivalence proved here between the logical
definition and acceptance by that model. The classes are also matched against
Mathlib's computability layer: RE is recursive enumerability, R = RE ∩ co-RE
is decidability and contains every class of the table from EXPSPACE down, every
RE-hard problem is undecidable, and RE ≠ co-RE.

The last row states completeness against a problem instead of a logic, which is
what “GI-complete” means. It agrees with the logical definitions where both
apply: `NP = below SAT`, `PTIME = below HORN-SAT` and their siblings are
theorems, so SAT-hardness is NP-hardness.

### Classes of functions

Here a problem attaches a number to each instance. Completeness is under
*parsimonious* reductions, which preserve the number, unless stated otherwise.

| Class | Logical characterization | Machine model | Problems proved complete |
| --- | --- | --- | --- |
| **FP** | QFO(LFP): sums and products of polynomial-time conditions; equivalently, binary digits computed by a least fixed point | deterministic polynomial-time Turing machine writing a number | the number written by a circuit · by unit propagation on a Horn formula · by such a machine |
| **#P** | the number of witnesses of an ∃SO sentence, equivalently a term of ΣQSO(FO) | nondeterministic polynomial-time Turing machine, counting its accepting runs | **SAT-family:** #SAT · #3SAT · #1-in-SAT<br>**Solutions of the threshold size:** #Clique · #Independent Set · #Vertex Cover · #Set Packing · #Set Cover · #Hitting Set · #Dominating Set · #Feedback Vertex Set · #Feedback Arc Set · #Steiner Tree<br>**Others:** #Exact Cover · #Knapsack · #0-1 Integer Programming · #Hamilton Circuit (directed & undirected) · counting the accepting runs of such a machine<br>**Under weaker reductions:** #DNF · #2SAT · #HORN-SAT · #Monotone-2SAT · #NAE-SAT · #Set Splitting · #3-Colorability · counting all independent sets or vertex covers · #BIS · #PP2DNF · the permanent (#Cycle Cover) · counting linear extensions, also in height two |
| **#P under ≤ᵗᵗ** | the closure of #P under first-order truth-table reductions: parallel first-order queries with parameters, the answers post-processed in QFO(LFP); contained in FP^#P | — | #DNF · #2SAT · #HORN-SAT · #Monotone-2SAT · #NAE-SAT · #Set Splitting · #3-Colorability · counting all independent sets or vertex covers · #BIS · #PP2DNF · the permanent (#Cycle Cover) · counting linear extensions, also in height two |
| **FPSPACE** | QSO(PFP): second-order sums and products over a partial fixed point | — | — |

The decision classes defined by a property of such a count, ⊕P, Mod_k P, PP,
C₌P and UP, are defined too, with the inclusions between them and PTIME, NP,
coNP, and PSPACE, and one complete problem each where one is known (⊕SAT,
Mod_k-SAT, and for PP and C₌P the comparison of the models of a CNF formula
by the value of a selected variable). NP and coNP are classes of the same
kind, for a nonzero and a zero count, and PTIME is to FP what NP is to #P:
the class of the problems asking whether a count is nonzero.

## Scope

These limitations are *intrinsic* to the machine-free approach; for what is
merely not built yet, see `ROADMAP.md`.

* **Complexity of problems, not of algorithms.** No cost model, hence no
  `O(·)`, no fine-grained complexity, no Δₖᵖ, and no hierarchy theorem:
  separating DTIME(f) from DTIME(2^f) is a statement about a clock, and there
  is none here to diagonalize against. What you prove is membership, hardness
  and completeness for the coarse classes above.
* **Instances are finite relational structures, not strings.** Strings come
  ordered and structures do not, so order-invariance is an explicit variant
  here, and theorems whose whole content is the *absence* of an order become
  statable. The machine bridges characterize the classes from inside the
  framework: from PTIME up by acceptance problems whose instances carry the
  machine, at L, NL and AC⁰ by a single machine, fixed once, deciding every
  instance. Their agreement with the usual presentations over string encodings
  is formalized for NP and PTIME, from the capture theorems of the Lax entries
  lax-988886 (Fagin) and lax-751879 (Immerman–Vardi) taken as hypotheses
  (`DescriptiveComplexity.Strings`), and for RE, where `mem_RE_iff_rePred`
  identifies the class with Mathlib's `REPred` on an encoding of finite
  structures. For the other classes it is classical and not formalized.
* **The reduction must be expressible in logic.** A poly-time reduction that is
  not FO-expressible cannot be used; gadgets often need a linear order, tags or
  extra dimensions, and arithmetic inside formulas is limited (addition and
  comparison are FO(≤); multiplication is not FO, being as hard as majority
  under constant-depth reductions, Vollmer 1999, Cor. 1.39 and 3.34). In
  practice no problem had to be dropped for this reason.

## Authorship, sources, and axioms

Almost none of the mathematics here is new. Most theorems are classical
and each module docstring names the source it follows. What is original
is the Lean formalization. **If a result here is traceable to a paper or
a textbook whose citation is missing, that is an oversight: please open
an issue.**

Lean code, including most proofs and docstrings, was written with the
assistance of various generative models from Anthropic (*Claude*).
Formalization choices, the library architecture, the main definitions and
theorems, and their alignment with the standard ones, were designed and
written or reviewed by the author. Responsibility for the whole rests
with the author.

All proofs are checked by Lean, locally and in continuous integration.
The library does not depend on any axioms apart from standard Lean ones:
`propext`, `Classical.choice` and `Quot.sound`. Neither `sorry`,
`admit`, nor `native_decide` is used.

## Related projects

* **[cslib-frontier](https://github.com/cslib-community/cslib-frontier)** (Lean 4
  and Mathlib, on top of [CSLib](https://github.com/leanprover/cslib); formerly
  Complexitylib) is machine-model-first: its classes are defined by
  resource-bounded multi-tape Turing machines, and hardness is a many-one
  reduction computed by a machine, in polynomial time or in logarithmic space.
  It reaches results out of scope here, notably the deterministic time
  hierarchy theorem and circuit lower bounds. At its revision of November 2026
  it has more than forty NP-complete problems, complete problems for NL, PTIME,
  PSPACE, every level of the polynomial hierarchy and EXPTIME, #P-completeness
  under parsimonious and one-call reductions, hardness under Turing reductions,
  and undecidability results; it has no complete problem for NEXPTIME or
  EXPSPACE. It also has a descriptive-complexity part over Mathlib's
  first-order syntax, with Fagin's theorem, the Immerman–Vardi theorem and
  the capture of NL by transitive closure stated for its machine classes over
  ordered structures. The two libraries differ in what a hardness theorem
  says: there, a reduction that a machine computes in polynomial time; here, a
  first-order reduction, which is the stronger statement, with the classes
  defined by logics and matched against their machines by separate theorems.
* **[poly-reductions](https://github.com/rosskopfs/poly-reductions)**
  (Isabelle/HOL, formerly Karp21) formalizes polynomial-time reductions between
  26 problems, all of Karp's 21 among them, with running times accounted for in
  NREST; the tree is rooted at SAT, whose NP-hardness is assumed rather than
  proved.
* **The Cook–Levin theorem** is mechanized against concrete models of computation
  by [Gäher and Kunze, ITP 2021](https://uds-psl.github.io/cook-levin/) in
  Coq/Rocq (call-by-value λ-calculus) and [Balbach, AFP
  2023](https://www.isa-afp.org/entries/Cook_Levin.html) in Isabelle/HOL
  (two-tape oblivious Turing machines). Here (`SAT_NP_complete`) it is proved for
  the logically defined `NP`, the identification with the machine class being a
  separate theorem.
* **[Cookbook reductions](https://doi.org/10.4230/LIPIcs.MFCS.2024.56)** (Grange,
  Vehlken, Vortmeier and Zeume, MFCS 2024) also specify reductions in first-order
  logic, but check them automatically in a teaching setting rather than in an
  interactive theorem prover.

## Use as a dependency

Lake builds a single Mathlib per workspace, so pick the release whose Mathlib
pin is the *same* as your project's, not merely a compatible one.

| DescriptiveComplexity | Mathlib | Toolchain |
| --- | --- | --- |
| `v1.5.0` | `v4.36.0` | `leanprover/lean4:v4.36.0` |
| `v1.4.1` | `v4.35.0` | `leanprover/lean4:v4.35.0` |
| `v1.4.0` | `v4.35.0` | `leanprover/lean4:v4.35.0` |
| `v1.3.0` | `v4.34.0` | `leanprover/lean4:v4.34.0` |
| `v1.2.2` | `v4.33.0` | `leanprover/lean4:v4.33.0` |
| `v1.2.1` | `v4.33.0` | `leanprover/lean4:v4.33.0` |
| `v1.2.0` | `v4.33.0` | `leanprover/lean4:v4.33.0` |
| `v1.1.0` | `v4.33.0-rc1` | `leanprover/lean4:v4.33.0-rc1` |
| `v1.0.0` | `v4.33.0-rc1` | `leanprover/lean4:v4.33.0-rc1` |
| `master` | latest pin, moves | see `lean-toolchain` |

Version numbers are the library's own and follow [semantic
versioning](https://semver.org/); the `lean-toolchain` file at each tag is
authoritative for the pin. A **patch** release keeps the Mathlib pin it was cut
against, and **a new pin always takes at least a minor bump** – so depend on
`~1.0.0`, which stays within a single pin, rather than on `^1.0.0`.

The package is indexed on
[Reservoir](https://reservoir.lean-lang.org/@PierreSenellart/descriptive-complexity),
so it can be required by name. In a `lakefile.toml`:

```toml
[[require]]
name = "descriptive-complexity"
scope = "PierreSenellart"
version = "~1.5.0"
```

or, in a `lakefile.lean`:

```lean
require "PierreSenellart" / "descriptive-complexity" @ "~1.5.0"
```

What follows `@` is a version *range*, not a version: Lake rejects a bare
number there.

To pin a commit, or to follow `master`, require it from git instead:

```toml
[[require]]
name = "descriptive-complexity"
git = "https://github.com/PierreSenellart/descriptive-complexity"
rev = "v1.5.0"
```

```lean
require "descriptive-complexity" from git
  "https://github.com/PierreSenellart/descriptive-complexity" @ "v1.5.0"
```

Pin a version tag or a commit hash rather than `master`, for reproducible
builds. Then `import DescriptiveComplexity` brings in the whole library; import
individual modules (for instance `DescriptiveComplexity.Problems.Sat`) to keep
build times down.

The library is written for Lean's module system. Importing a module gives its
public interface: the vocabularies, the problem semantics, the classes, the
reductions and interpretations, and the completeness, membership and hardness
theorems, which is also exactly what the API documentation shows. Its public
definitions are exposed, so a client can unfold them. The lemmas and gadget
formulas behind the theorems are private to their files, and nothing outside the
library can name them; the library's own modules reach them with `import all`,
which Lake permits within one package only. A module re-exports (with
`public import`) only what its own statements need, so importing a single
problem module brings what that module's theorems are about and not the rest of
the library.

## From a paper to a checked theorem

`formalize/` is a tool that takes a complexity result of a paper, such as
“this problem is NP-complete”, to a theorem checked against this library, in
three stages, each one session of a coding agent followed by a check that
does not depend on the session:

1. the problem is defined with Mathlib only, and a person reads that
   definition against the paper;
2. the result is stated with the library – a vocabulary, the problem on
   structures, an encoder and a decoder – for a claim that the person
   dictates, and a linter checks that the encoder and the decoder are
   computable in polynomial time;
3. the statement is proved, or the session reports why it could not be.

```
formalize/formalize new vc --paper paper.pdf --result "Theorem 3: … is NP-complete"
formalize/formalize problem vc
formalize/formalize accept vc --by "A. Reader"
formalize/formalize statement vc --claim NP.Complete
formalize/formalize proof vc
```

`formalize/README.md` describes the stages, the forms of claim, the checks,
and what is trusted at the end.

## Documentation

* **Paper**: P. Senellart and A. Gnatenko, *Descriptive Complexity in Lean:
  Completeness by First-Order Reductions*, September 2026,
  [arXiv:2609.18261](https://arxiv.org/abs/2609.18261) – the design of the
  library and its main results. To cite the library, cite this paper;
  `CITATION.cff` has the metadata, and the DOI above identifies the software
  itself.
* **API reference**:
  <https://pierresenellart.github.io/descriptive-complexity/DescriptiveComplexity.html>
  – the `DescriptiveComplexity` module page is a part-by-part map of the library,
  and every declaration is documented on its own page. Rebuilt from `master` on
  every push.
* **Tutorials**: `DescriptiveComplexity/Examples/ConjunctiveQueries.lean` and
  `DescriptiveComplexity/Examples/GraphCrawling.lean`, worked examples read top
  to bottom, each walking through a new problem domain in the order a user meets
  it (concrete problem → encoding → vocabulary and semantics → faithfulness →
  membership → hardness → completeness). The shortest instance of the same
  loop is `DescriptiveComplexity/Problems/SubgraphIso.lean` with its
  `SubgraphIso/Encoding.lean`: a catalog problem, then its concrete encoding
  and a decoder with no well-formedness condition.
  A third one, `DescriptiveComplexity/Examples/ProbabilisticQueries.lean`, does
  the same for a counting problem, query evaluation over probabilistic
  databases, ending with a concrete database type, its computed weighted
  count, its faithful encoding and a decoder, and closing on a query of the
  easy side, in FP.
* **Planned work**: `ROADMAP.md` – locality theorems and 0-1 laws for the
  inexpressibility track, the graph-isomorphism degree, MaxSNP and the
  W-hierarchy, finer reduction notions, and further complete problems for
  PTIME, PSPACE and the exponential classes.

## Lax archive

Parts of the library are registered in the [Lax
archive](https://laxarchive.org/), the archive for machine-checked mathematics,
as submissions whose concepts restate the library's definitions and state its
theorems, and whose proofs are the library's own, sliced to what those
statements use. Each submission is frozen at one library version on the
archive's Lean environment of the time; the commit it was registered from
carries the submission's id as a tag.

| Submission | Statements | Library | Environment |
| --- | --- | --- | --- |
| [lax-904597](https://laxarchive.org/lax-904597/) | The Cook–Levin theorem ([`CookLevin`](https://laxarchive.org/lax-904597/Lax904597.CookLevin.html)), its machine form ([`MachineForm`](https://laxarchive.org/lax-904597/Lax904597.MachineForm.html)), the closure laws of NP ([`NPClass`](https://laxarchive.org/lax-904597/Lax904597.NPClass.html)); concepts for decision problems, first-order interpretations and reductions, second-order definability, complexity classes with cofinal hardness, SAT and machine acceptance | `v1.2.2` | Lean `v4.33.0` |
| [lax-799700](https://laxarchive.org/lax-799700/) | A catalog of thirty NP-complete problems, one concept module per family with the problem, its invariance, its characterization and its NP-completeness as statements: Karp's twenty-one (SAT in the core), 3SAT, NAE-SAT, NAE-3SAT, 1-in-SAT, Independent Set, Dominating Set, Subgraph Isomorphism, Set Splitting, the edge-weighted Steiner tree, 3-colorability and `k`-colorability ([the module list](https://laxarchive.org/lax-799700/)); the proofs assume the core's statements, so the archive's proof network is the reduction tree | `v1.2.2` | Lean `v4.33.0` |
| [lax-117614](https://laxarchive.org/lax-117614/) | Graph crawling is NP-complete ([`GraphCrawlingNPComplete`](https://laxarchive.org/lax-117614/Lax117614.GraphCrawlingNPComplete.html)), Proposition 4 of the EDBT 2026 paper, whose extended version is carried and marked; the packaged instances, their faithful and size-honest encoding, the decoder, and NP-completeness on well-formed websites ([`CrawlDecoding`](https://laxarchive.org/lax-117614/Lax117614.CrawlDecoding.html)) | `v1.2.2` | Lean `v4.33.0` |
| [lax-624099](https://laxarchive.org/lax-624099/) | RE as the class definable with value invention; FINSAT, CODEHALT, HALT and PCP RE-complete ([`FinsatREComplete`](https://laxarchive.org/lax-624099/Lax624099.FinsatREComplete.html) and siblings); RE as Mathlib's recursive enumerability ([`REIsRecursivelyEnumerable`](https://laxarchive.org/lax-624099/Lax624099.REIsRecursivelyEnumerable.html)); RE-hard problems undecidable, Trakhtenbrot's theorem ([`Trakhtenbrot`](https://laxarchive.org/lax-624099/Lax624099.Trakhtenbrot.html)), the halting problems and PCP undecidable, RE ≠ co-RE, NP ⊆ RE; 26 concepts, one per statement | `v1.2.2` | Lean `v4.33.0` |
| [lax-420092](https://laxarchive.org/lax-420092/) | Boolean conjunctive query evaluation and containment are NP-complete ([`EvaluationNPComplete`](https://laxarchive.org/lax-420092/Lax420092.EvaluationNPComplete.html), [`ContainmentNPComplete`](https://laxarchive.org/lax-420092/Lax420092.ContainmentNPComplete.html)), the Chandra–Merlin theorem ([`ChandraMerlin`](https://laxarchive.org/lax-420092/Lax420092.ChandraMerlin.html)), the reductions between the two problems, the faithful encoding of packaged instances, the decoder and completeness on well-formed instances; 12 concepts, one per statement | `v1.2.2` | Lean `v4.33.0` |
| [lax-485149](https://laxarchive.org/lax-485149/) | NL as the class definable in the Krom fragment and L as the class definable in FO(DTC); the Immerman–Szelepcsényi theorem for FO(TC) ([`ImmermanSzelepcsenyi`](https://laxarchive.org/lax-485149/Lax485149.ImmermanSzelepcsenyi.html)), NL = FO(TC) ([`NLIsTransitiveClosure`](https://laxarchive.org/lax-485149/Lax485149.NLIsTransitiveClosure.html)), NL = coNL ([`NLEqCoNL`](https://laxarchive.org/lax-485149/Lax485149.NLEqCoNL.html)), L = coL, L ⊆ NL ⊆ NP; REACH, UNREACH and 2SAT NL-complete ([`ReachNLComplete`](https://laxarchive.org/lax-485149/Lax485149.ReachNLComplete.html) and siblings), REACHd and UNREACHd L-complete; NL and L as acceptance by two-way multihead automata ([`NLByAutomata`](https://laxarchive.org/lax-485149/Lax485149.NLByAutomata.html), [`LByAutomata`](https://laxarchive.org/lax-485149/Lax485149.LByAutomata.html)); 34 concepts, one per statement | `v1.2.2` | Lean `v4.33.0` |
| [lax-535992](https://laxarchive.org/lax-535992/) | PTIME as the class definable in the Horn fragment; SO-Horn = FO(LFP) and the Immerman–Vardi theorem ([`ImmermanVardi`](https://laxarchive.org/lax-535992/Lax535992.ImmermanVardi.html)), FO(LFP) closed under complement, PTIME = coPTIME, FO(≤, IFP) = PTIME ([`InflationaryIsLeastFixedPoint`](https://laxarchive.org/lax-535992/Lax535992.InflationaryIsLeastFixedPoint.html)); HORN-SAT, CVP and GAME PTIME-complete ([`HornSatPTIMEComplete`](https://laxarchive.org/lax-535992/Lax535992.HornSatPTIMEComplete.html) and siblings), deterministic machine acceptance PTIME-complete with PTIME as reducibility to it ([`DeterministicMachinePTIMEComplete`](https://laxarchive.org/lax-535992/Lax535992.DeterministicMachinePTIMEComplete.html)); PTIME ⊆ NP, L ⊆ NL ⊆ PTIME; 24 concepts, one per statement | `v1.2.2` | Lean `v4.33.0` |
| [lax-564036](https://laxarchive.org/lax-564036/) | The polynomial hierarchy as logically defined levels, with PTIME and coPTIME at level 0, coNP, PH and DP; Πₖ = co-Σₖ ([`HierarchyDuality`](https://laxarchive.org/lax-564036/Lax564036.HierarchyDuality.html)), the levels nested ([`HierarchyInclusions`](https://laxarchive.org/lax-564036/Lax564036.HierarchyInclusions.html)), PTIME ⊆ coNP ([`PolynomialTimeInHierarchy`](https://laxarchive.org/lax-564036/Lax564036.PolynomialTimeInHierarchy.html)), NP ∪ coNP ⊆ DP ⊆ Σ₂ ∩ Π₂; TAUT, 3-DNF-TAUT and 3-UNSAT coNP-complete, SAT-UNSAT DP-complete, QBF with k blocks complete for each level ([`QbfComplete`](https://laxarchive.org/lax-564036/Lax564036.QbfComplete.html)); each level by alternating Turing machines ([`AlternatingMachineComplete`](https://laxarchive.org/lax-564036/Lax564036.AlternatingMachineComplete.html)); 23 concepts, one per statement | `v1.2.2` | Lean `v4.33.0` |
| [lax-895169](https://laxarchive.org/lax-895169/) | AC⁰ as definability in FO(≤, +, ×); FO(≤, +, ×) = FO(≤, +, BIT) ([`ACZeroIsBitLogic`](https://laxarchive.org/lax-895169/Lax895169.ACZeroIsBitLogic.html)), AC⁰ as the logarithmic-time hierarchy ([`ACZeroIsLogTime`](https://laxarchive.org/lax-895169/Lax895169.ACZeroIsLogTime.html)), closure under complement, FO(≤) ⊆ AC⁰, AC⁰ ⊆ L ⊆ NL ([`ACZeroInLogSpace`](https://laxarchive.org/lax-895169/Lax895169.ACZeroInLogSpace.html)) and AC⁰ ⊆ PTIME through FO(LFP) and FO(≤, IFP) ([`ACZeroInPTIME`](https://laxarchive.org/lax-895169/Lax895169.ACZeroInPTIME.html)); 11 concepts, one per statement | `v1.2.2` | Lean `v4.33.0` |
| [lax-134656](https://laxarchive.org/lax-134656/) | PSPACE as definability in SO(TC), which needs no order ([`TransitiveClosureWithoutOrder`](https://laxarchive.org/lax-134656/Lax134656.TransitiveClosureWithoutOrder.html)); FO(≤, PFP) = SO(TC) = PSPACE ([`PartialFixedPointCapture`](https://laxarchive.org/lax-134656/Lax134656.PartialFixedPointCapture.html)), PSPACE = coPSPACE ([`PSPACEEqCoPSPACE`](https://laxarchive.org/lax-134656/Lax134656.PSPACEEqCoPSPACE.html)), PH ⊆ PSPACE ([`HierarchyInPSPACE`](https://laxarchive.org/lax-134656/Lax134656.HierarchyInPSPACE.html)), FO(IFP) ⊆ FO(PFP); QSAT and SUCCINCT-REACH PSPACE-complete ([`QsatPSPACEComplete`](https://laxarchive.org/lax-134656/Lax134656.QsatPSPACEComplete.html) and [`SuccinctReachPSPACEComplete`](https://laxarchive.org/lax-134656/Lax134656.SuccinctReachPSPACEComplete.html)), PSPACE by Turing machines in bounded space, deterministic or not ([`SpaceMachinesPSPACEComplete`](https://laxarchive.org/lax-134656/Lax134656.SpaceMachinesPSPACEComplete.html)); the Abiteboul–Vianu theorem, on ordered structures and without an order ([`AbiteboulVianu`](https://laxarchive.org/lax-134656/Lax134656.AbiteboulVianu.html)); 22 concepts | `v1.2.2` | Lean `v4.33.0` |
| [lax-604544](https://laxarchive.org/lax-604544/) | The degree of a problem, completeness for a degree as mutual reducibility ([`DegreeOfAProblem`](https://laxarchive.org/lax-604544/Lax604544.DegreeOfAProblem.html)); NP, coNP, PTIME, NL, and RE as the degrees of their complete problems ([`ClassesAsDegrees`](https://laxarchive.org/lax-604544/Lax604544.ClassesAsDegrees.html)); Graph, Digraph, and DAG Isomorphism in NP ([`IsomorphismInNP`](https://laxarchive.org/lax-604544/Lax604544.IsomorphismInNP.html)) and GI-complete ([`GraphIsomorphismDegree`](https://laxarchive.org/lax-604544/Lax604544.GraphIsomorphismDegree.html)); 10 concepts | `v1.2.2` | Lean `v4.33.0` |
| [lax-366625](https://laxarchive.org/lax-366625/) | Counting problems and parsimonious reductions; #P by witness counting and #P = ΣQSO(FO) ([`SharpPAsQuantitativeLogic`](https://laxarchive.org/lax-366625/Lax366625.SharpPAsQuantitativeLogic.html)), FP by QFO(LFP) and by binary digits ([`FPByDigits`](https://laxarchive.org/lax-366625/Lax366625.FPByDigits.html)), both closed under parsimonious reductions; #SAT parsimoniously #P-complete ([`SharpSatComplete`](https://laxarchive.org/lax-366625/Lax366625.SharpSatComplete.html)), #P as reducibility to counting accepting runs ([`CountingRunsComplete`](https://laxarchive.org/lax-366625/Lax366625.CountingRunsComplete.html)), NP as the supports of #P ([`SharpPAndNP`](https://laxarchive.org/lax-366625/Lax366625.SharpPAndNP.html)); the numbers written by a circuit, by unit propagation, and by a deterministic machine FP-complete ([`FPComplete`](https://laxarchive.org/lax-366625/Lax366625.FPComplete.html)); 22 concepts | `backport-lean-4.33` | Lean `v4.33.0` |
| [lax-945089](https://laxarchive.org/lax-945089/) | Separations without complexity-theoretic assumptions: Ehrenfeucht–Fraïssé games and their method ([`EhrenfeuchtMethodology`](https://laxarchive.org/lax-945089/Lax945089.EhrenfeuchtMethodology.html)), games on sets and on linear orders, pebble games and the invariance of k-variable formulas and inductions ([`PebbleInvariance`](https://laxarchive.org/lax-945089/Lax945089.PebbleInvariance.html)); EVEN not first-order definable, with or without order ([`EvenNotFirstOrder`](https://laxarchive.org/lax-945089/Lax945089.EvenNotFirstOrder.html)), FO(≤) ⊊ FO(DTC) ⊆ FO(TC) ([`FirstOrderBelowTransitiveClosure`](https://laxarchive.org/lax-945089/Lax945089.FirstOrderBelowTransitiveClosure.html)), FO(≤) ⊊ AC⁰ ([`FirstOrderBelowACZero`](https://laxarchive.org/lax-945089/Lax945089.FirstOrderBelowACZero.html)), order-free FO(IFP) misses PTIME ([`OrderFreeInductionMissesPTIME`](https://laxarchive.org/lax-945089/Lax945089.OrderFreeInductionMissesPTIME.html)), PARITY in L and not first-order, first-order reductions strictly weaker than FO(DTC) reductions ([`ReductionsBelowLogSpace`](https://laxarchive.org/lax-945089/Lax945089.ReductionsBelowLogSpace.html)); 18 concepts | `v1.2.2` | Lean `v4.33.0` |
| [lax-280166](https://laxarchive.org/lax-280166/) | Seventeen parsimoniously #P-complete problems, each counting the solutions of an NP-catalog problem at exactly the threshold size, with its support: #3SAT, #1-in-SAT, #Exact Cover, #Knapsack, #0-1 Integer Programming, #Clique, #Independent Set, #Vertex Cover, #Set Packing, #Set Cover, #Hitting Set, #Dominating Set, #Feedback Vertex Set, #Feedback Arc Set, #Steiner Tree, #Directed Hamilton Circuit, and #Hamilton Circuit ([`CliqueComplete`](https://laxarchive.org/lax-280166/Lax280166.CliqueComplete.html) and siblings); the proofs follow the reduction tree rooted at #SAT; 33 concepts | `backport-lean-4.33` | Lean `v4.33.0` |
| [lax-175070](https://laxarchive.org/lax-175070/) | ⊕P, Mod_k P, PP, C₌P, and UP as properties of witness counts ([`CountDefinability`](https://laxarchive.org/lax-175070/Lax175070.CountDefinability.html)); UP ⊆ NP, UP ⊆ ⊕P, NP ⊆ PP, coNP ⊆ PP ([`CountClassInclusions`](https://laxarchive.org/lax-175070/Lax175070.CountClassInclusions.html)), ⊕P and PP closed under complement ([`CountClassComplements`](https://laxarchive.org/lax-175070/Lax175070.CountClassComplements.html)); ⊕SAT and Mod_k-SAT complete, with the transfer from parsimonious #P-completeness and the machine characterizations ([`ParitySatComplete`](https://laxarchive.org/lax-175070/Lax175070.ParitySatComplete.html)); SelMajSAT PP-complete and SelEqSAT C₌P-complete ([`SelectedSatComplete`](https://laxarchive.org/lax-175070/Lax175070.SelectedSatComplete.html)); 8 concepts | `backport-lean-4.33` | Lean `v4.33.0` |
| [lax-859101](https://laxarchive.org/lax-859101/) | One-call reductions (a relativized interpretation and a post-processing term) and the one-call closure of a class; strong subtractive reductions and subtractive reducibility; one-call reductions compose ([`OneCallClosure`](https://laxarchive.org/lax-859101/Lax859101.OneCallClosure.html)), #P closed under subtractive reductions ([`SubtractiveClosure`](https://laxarchive.org/lax-859101/Lax859101.SubtractiveClosure.html)); #DNF #P-complete both ways ([`DnfComplete`](https://laxarchive.org/lax-859101/Lax859101.DnfComplete.html)); #NAE-SAT, #Set Splitting, #3-Colorability, all independent sets and vertex covers, #2SAT, #HORN-SAT, #Monotone-2SAT, #BIS, and #PP2DNF one-call #P-complete ([`RestrictedSatComplete`](https://laxarchive.org/lax-859101/Lax859101.RestrictedSatComplete.html) and siblings), the proofs following the reduction tree; 20 concepts | `backport-lean-4.33` | Lean `v4.33.0` |
| [lax-480241](https://laxarchive.org/lax-480241/) | The exponential classes as logically defined classes, through exponential expansions ([`Expansions`](https://laxarchive.org/lax-480241/Lax480241.Expansions.html)): EXPTIME and EXPSPACE by second-order least and partial fixed points, NEXPTIME as NP read one exponential up ([`ExponentialClasses`](https://laxarchive.org/lax-480241/Lax480241.ExponentialClasses.html)); EXPTIME = PTIME and EXPSPACE = PSPACE read one exponential up, with or without order ([`ExponentialCaptures`](https://laxarchive.org/lax-480241/Lax480241.ExponentialCaptures.html)); EXPTIME = coEXPTIME and EXPSPACE = coEXPSPACE ([`ExponentialComplements`](https://laxarchive.org/lax-480241/Lax480241.ExponentialComplements.html)); PTIME ⊆ PSPACE ⊆ EXPTIME ⊆ NEXPTIME ⊆ EXPSPACE, NP ⊆ NEXPTIME, and PH ⊆ EXPTIME ([`ExponentialInclusions`](https://laxarchive.org/lax-480241/Lax480241.ExponentialInclusions.html)); acceptance by alternating machines in bounded space EXPTIME-complete, i.e., APSPACE = EXPTIME ([`APSPACEIsEXPTIME`](https://laxarchive.org/lax-480241/Lax480241.APSPACEIsEXPTIME.html)); 10 concepts | `v1.2.2` | Lean `v4.33.0` |
| [lax-794877](https://laxarchive.org/lax-794877/) | Probabilistic query evaluation over tuple-independent databases: possible worlds and the probability of a query, an instance with 2^k worlds ([`WorldCount`](https://laxarchive.org/lax-794877/Lax794877.WorldCount.html)); counting worlds in #P ([`WorldsInSharpP`](https://laxarchive.org/lax-794877/Lax794877.WorldsInSharpP.html)) and the probability as a ratio of two #P numbers ([`ProbabilityRatio`](https://laxarchive.org/lax-794877/Lax794877.ProbabilityRatio.html)); the probability of h₀ #P-hard under one-call reductions, from #PP2DNF ([`H0Complete`](https://laxarchive.org/lax-794877/Lax794877.H0Complete.html)); the probability of ∃x y, R(x) ∧ S(x, y) in FP ([`HierarchicalQueryInFP`](https://laxarchive.org/lax-794877/Lax794877.HierarchicalQueryInFP.html)); a concrete database and its probability ([`ExampleDatabaseProbability`](https://laxarchive.org/lax-794877/Lax794877.ExampleDatabaseProbability.html)); 11 concepts | `backport-lean-4.33` | Lean `v4.33.0` |
| [lax-822549](https://laxarchive.org/lax-822549/) | Wide machines, whose tape cells and time steps are the subsets of the instance ([`WideMachines`](https://laxarchive.org/lax-822549/Lax822549.WideMachines.html)); wide acceptance in NEXPTIME, NEXPTIME-complete with a regular input channel, and EXPSPACE-complete in space, deterministic or not ([`WideMachinesComplete`](https://laxarchive.org/lax-822549/Lax822549.WideMachinesComplete.html)); square tiling of side 2^n NEXPTIME-complete and corridor tiling of width 2^n EXPSPACE-complete ([`TilingsComplete`](https://laxarchive.org/lax-822549/Lax822549.TilingsComplete.html)); 6 concepts | `v1.2.2` | Lean `v4.33.0` |
| [lax-832283](https://laxarchive.org/lax-832283/) | NP and PTIME against the definitions of the Lax entries for Fagin's theorem and the Immerman–Vardi theorem, with no capture theorem assumed, fixed points that nest, negate, and carry parameters included ([`LogicalBridge`](https://laxarchive.org/lax-832283/Lax832283.LogicalBridge.html)); from those two theorems, NP and PTIME as the textbook classes on binary encodings, by certificates checked or a language decided by a polynomial-time Mathlib machine, with SAT and HORN-SAT as examples ([`MachineBridge`](https://laxarchive.org/lax-832283/Lax832283.MachineBridge.html)); 3 concepts | `backport-lean-4.33` | Lean `v4.33.0` |

A submission building on these notions can require the concept package of
the earlier one instead of restating them. The submissions live under `lax/`
in this repository, one folder each, which the archive reads at a commit and
a path; the folder is kept out of release archives. Each is generated by
[lax-export](https://github.com/PierreSenellart/lax-export) from its
`export.yaml`, the concept and bridge modules being written by hand, and the
docstring of a registered theorem names its statement in the archive.

## Building

The toolchain in `lean-toolchain` must match the pinned Mathlib version.

```
lake exe cache get   # fetch Mathlib build cache
lake build
```
