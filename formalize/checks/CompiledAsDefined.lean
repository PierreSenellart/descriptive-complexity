import Lean
/-! Compiled code must be the definition: lists the declarations of the
statement files (modules `Problem` and `Spec`) whose compiled code is not
derived from their logical definition, namely those with the attribute
`extern` or `implemented_by` (except the constructor index that Lean
generates for an inductive type), and the opaque ones (which include every
`partial def`). The check that a coding is computable compiles it, and for
such a declaration the code that is compiled is not what the statement is
about. `csimp` is not listed: it needs a proof that the two definitions are
equal. One line `EXTERNAL<tab>kind<tab>declaration` each, then `EXTERNAL DONE`. -/
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let idxs := [`Problem, `Spec].filterMap env.getModuleIdx?
  for (n, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    unless idxs.contains i do continue
    if isExtern env n then IO.println s!"EXTERNAL\textern\t{n}"
    if let some t := Compiler.getImplementedBy? env n then
      -- Lean itself implements the constructor index `T.ctorIdx` of an inductive type `T`
      -- by `T.ctorIdx._impl`; no declaration of a file can take either name.
      let generated := t == n ++ `_impl && (n matches .str _ "ctorIdx") &&
        ((env.find? n.getPrefix).map (· matches .inductInfo ..)).getD false
      unless generated do IO.println s!"EXTERNAL\timplemented_by\t{n}"
    if ci matches .opaqueInfo .. then IO.println s!"EXTERNAL\topaque\t{n}"
  IO.println "EXTERNAL DONE"
