# Roadmap

Work **not yet done**, and nothing else: an item is deleted once built. Effort
is marked [S] short, [M] medium, [L] long, [XL] very long, [R] research-level.

The library serves two purposes, and an item belongs here only if it serves
one: **tools for proving membership, hardness, and completeness with logic**,
i.e., with first-order reductions and definability, whatever the application;
and **results about descriptive complexity itself**. It is an alternative to
machine-based formalizations, not a competitor of them.

## Next, in this order

1. **Interpolation under `≤ᵗᵗ`** (§1).
2. **Datalog** (§2).
3. **Schaefer's dichotomy** (§3).
4. **Locality**, then the **0-1 laws** (§3).

## 1. Reductions and classes for hardness proofs

- **Interpolation** [L]: the exact solution of a linear system with entries of
  polynomially many digits, in QFO(LFP), as a post-processing of `≤ᵗᵗ`
  (`Counting/TruthTable*.lean`, `Counting/Digits/`). Fraction-free (Bareiss)
  elimination keeps every intermediate value an integer and every division
  exact. It is the step of the many-call counting reductions in the
  literature (polynomial interpolation over oracle answers). A rational value,
  such as a Shapley value or a probability, is stated as an integer: the value
  times a fixed definable denominator. First consumer: the counting problems
  of [Provan and Ball 1983][provan1983complexity].
- **Adaptive reductions, the oracle under a binder** [L]: queries mentioning
  the relation a fixed point builds (`Δ₂ᵖ`, adaptive counting reductions `≤ᵀ`)
  or a guessed relation (`NP^NP = Σ₂ᵖ`). New syntax in each logic.
- **Oracle answers for decision classes** [M]: `P ∈ 𝒞` relative to `Q` when
  `P A ↔ P' (A + answers)` for first-order query families. Gives `Θ₂ᵖ`, the
  Boolean hierarchy, and lowness (`NL^NL = NL`).
- **Quantifier-free projections** [L]: track quantifier-freeness, projections,
  and dimension through composition, so that catalog theorems read “complete
  under qfps”, as in Immerman's book.
- **The relativized field of `ComplexityClass`** [S–M]: a
  `mem_of_relOrderedReduction` field. Consumers: the generic `C = below Q₀`,
  and an `iff` for `le_dtmAcceptSpace_of_mem_PSPACE`.
- **`≤ˡᶠᵖ` above PSPACE** [M–L]: closure of the exponential classes under
  FO(LFP) reductions, by pulling back the iteration of the class's own logic.
- **Optimization** [L]: problems with a cost, a feasibility predicate on
  solutions, and a validity predicate on instances, kept apart; L-reductions
  with an additive constant, a first-order solution reader, and the transfer
  theorem stated against an iso-invariant measure. Tests: Max Cut, and
  minimum Set Cover to the crawling problem of `Examples/GraphCrawling.lean`.
  Then **MaxSNP** as kernels-as-data (a sibling of `ComplexityClass`),
  memberships, the L-reduction catalog, and MAX-3SAT MaxSNP-complete [XL],
  which needs a clause-as-tuple vocabulary.
- **The W-hierarchy as a degree** [L]: a parameter is the size of a marked
  set; slicewise reductions are interpretation families indexed by it; W[1]
  is the degree below Clique (Downey, Fellows, and Regan). The one theorem of
  substance: every slicewise Σ₁-definable problem reduces to Clique. The
  classes are the nonuniform ones, and FPT membership is out of reach.

## 2. Source problems

- **PTIME**: **Datalog** (fixed program) [M], nearly the image of the
  IFP/Horn capture; Monotone, NAND, and NOR CVP [M], by dual-rail doubling
  ([Vollmer 1999][vollmer1999introduction] Thm 4.87–4.88); GEN [M], from
  HORN-SAT with binary bodies; UNIT [M], Tseitin clauses of CVP; LFMIS [M–L],
  from an ordered source.
- **NP**: X3C [M–L]; 3-Partition [L], whose arithmetic must first be checked
  FO-expressible; Bin Packing [M], after it.
- **PSPACE**: Generalized Geography and the game problems [L].
- **EXPTIME**: succinct GAME [L], drawn out of the wide machine as the tilings
  were.
- **NEXPTIME**: EPR's hardness [XL] ([Lewis 1980][lewis1980complexity]),
  from a machine rather than a tiling, coordinates as bit-vectors indexed by
  the instance, increments through auxiliary relations.
- **The GI degree** [M each]: an entry is a gadget and an `IsoReflecting`
  proof. Hypergraph isomorphism first, then colored and bipartite graphs, then
  finite automata. Graph Automorphism and Group Isomorphism lie below it.

## 3. Descriptive complexity

- **Schaefer's dichotomy** [M for pp-interpretations, R for the dichotomy]:
  “`B'` pp-interprets `B`” gives `CSP(B) ≤ᶠᵒ CSP(B')`; every tractable
  Boolean case is in the catalog except the affine one.
- **Locality (Hanf, Gaifman)** [L]: connectivity and acyclicity without
  bespoke strategies.
- **0-1 laws** (Glebskii et al., Fagin) [L].
- **Further uses of the games** [M], and **order necessity** [R]: a catalog
  reduction provably without an order-free counterpart, separating `≤ᶠᵒ` from
  `≤ᶠᵒ[≤]`.
- **FO(COUNT)** [L]: TC⁰ as `FO[MAJ; <, BIT]`, ACC⁰ beside it
  ([Vollmer 1999][vollmer1999introduction] Cor 4.77). In LOGSPACE through a
  substitution lemma generalizing `evalArithP`, of which it is an instance.
- **PARITY ∉ AC⁰** [XL]: by the polynomial method
  ([Vollmer 1999][vollmer1999introduction] §3.3), against a non-uniform circuit
  model with the easy compilation of `AC0Definable` into it. Gives
  `AC⁰ ⊊ LOGSPACE`, and `AC⁰ ⊊ AC⁰[p] ⊊ TC⁰` with FO(COUNT).
- **`FO(≤, +) ⊊ FO(≤, +, ×)`** [L]: primality of the universe, by
  semilinearity ([Schweikardt 2005][schweikardt2005arithmetic] §3.2); needs
  Presburger quantifier elimination.
- **AC⁰ as a `ComplexityClass`** [XL, only for a consumer]: closure under
  `≤ᶠᵒ` needs the arithmetic of `n^d` defined from that of `n`.
- **Spectra** [M]: Fagin's generalized spectra and NP.
- **`LOGSPACE.exp = PSPACE`** [M–L]: the converse inclusion reads the walk
  graph deterministically.
- **FPSPACE** [M each]: QFO(PFP) and its inclusion of `#P`, first-order sums
  above second-order binders, a complete problem, the capture theorem.
- **The hierarchy inside `#P`** [M–L]: `#Σ₀ ⊊ #Σ₁ ⊊ #Π₁ ⊊ #Σ₂ ⊊ #Π₂ = #P`
  (Saluja, Subrahmanyam, and Thakur 1995): inclusions and memberships first,
  separations after.
- **`R` of FP** [M]: the decision version of an FP problem by a property of
  numbers decidable on binary digits is in PTIME.
- **`⊕P` as the parities of `#P`** [M, possibly open here]: prove it, by
  canonizing the order inside the kernel, or record why it fails.

## 4. Interoperability

- **A bridge with cslib-frontier** [L, blocked until it is released on stable
  Lean]: transfer membership, hardness, and completeness between the two
  settings, at NP and PTIME first, so that a result proved in either carries
  over.

## 5. Framework

- **Exposure** [M]: `@[no_expose]` on bodies that are implementation, with
  their definitional theorems made private; shared private helpers behind the
  `import all` edges become public modules.
- **Housekeeping** [S]: the node machinery of `Sat/Tseitin.lean` to top level;
  `blockSym` / `repAssign` of `Qbf/Membership.lean` folded into
  `SecondOrderReplicate.lean`.

## Deferred

- **Toda's theorem** `PH ⊆ BP·⊕P` [L+], a tool for hardness transfers, with
  its prerequisites: amplification for `R·` beyond a constant and for `BP·`
  by majority, and Sipser–Gács–Lautemann.
- **The `k`-fold exponential classes** (an expansion of an expansion) and **the
  arithmetical hierarchy** above RE [L each].

## Not planned

- **New machine bridges**: alternation equalities, polynomial bounds on
  encoders and decoders, a string-encoding layer. Machine work is limited to
  drawings that prove hardness.
- **Counting classes without a logic** (GapL, `#L`, TotP, the structure of
  `Mod_k P`, PP closed under intersection): a class enters with its logical
  characterization.
- **`PTIME ≠ EXPTIME`** by diagonalization: a hierarchy theorem, not a tool.
- **Composing an expansion with an interpretation in the outer order**, and
  the generic succinctness theorem: the composite is not first-order over the
  base, and hardness discharges inherit their logic's quantifiers.
- **Complete problems for AC⁰, RP, or BPP**: none expected under `≤ᶠᵒ[≤]`;
  for RP and BPP only promise versions have them.
- **FO(LFP) ⊆ NP directly**, definable approximation, and the strictness of
  the Kolaitis–Thakur hierarchy.
- **Domain layers** (query languages, automata, Datalog combined complexity)
  and problems needing one (context-free membership, regular expressions,
  Petri nets, board games). Individual problems of standing are welcome.
