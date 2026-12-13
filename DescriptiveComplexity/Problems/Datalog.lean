/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Datalog.Membership
public import DescriptiveComplexity.Problems.Datalog.Circuit
public import DescriptiveComplexity.Problems.Cvp

/-!
# The data complexity of Datalog is `PTIME`-complete

The query of a fixed Datalog program (`DescriptiveComplexity.DatalogQuery`)
is always in polynomial time
(`DescriptiveComplexity.datalogQuery_mem_PTIME`), and some program's query is
`PTIME`-complete
(`DescriptiveComplexity.datalogQuery_cvpProgram_PTIME_complete`): the data
complexity of Datalog is `PTIME`-complete
([Vardi 1982][vardi1982complexity]; [Immerman 1986][immerman1986relational]).

Membership reads the program as a definition in FO(LFP), its extensional
atoms becoming the guards of the rules, and concludes by Immerman–Vardi.
Hardness needs no reduction: the program
`DescriptiveComplexity.cvpProgram` computes both rails of the dual-rail
semantics of circuits, which is how CVP is defined, so its query is CVP
(`DescriptiveComplexity.datalogQuery_cvpProgram`).
-/

@[expose] public section

namespace DescriptiveComplexity

/-- **The query of the circuit program is `PTIME`-complete**: there is a fixed
Datalog program whose evaluation is `PTIME`-complete. -/
theorem datalogQuery_cvpProgram_PTIME_complete : PTIME.Complete (DatalogQuery cvpProgram) :=
  datalogQuery_cvpProgram ▸ CVP_PTIME_complete

end DescriptiveComplexity
