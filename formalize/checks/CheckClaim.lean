import @IMPORT@
/-!
The claim dictated for the statement (`@CLAIM@`, or `@MEM@` and `@HARD@`)
has to name notions of the library: every constant that it resolves to, in
the context where the check of the statement elaborates it, is declared in a
module of the library or of its dependencies, and not in a file of the run
directory. Otherwise a statement file could declare the name that the claim
uses, with a meaning of its own.
-/
open Lean Meta Elab Term
open DescriptiveComplexity

def claimTerms : List String := [@TERMS@]

/-- The identifiers of a piece of syntax. -/
partial def idents (stx : Syntax) : Array Name :=
  match stx with
  | .ident _ _ n _ => if n.isAnonymous then #[] else #[n]
  | .node _ _ args => args.foldl (fun acc a => acc ++ idents a) #[]
  | _ => #[]

run_meta do
  let env ← getEnv
  let ofLibrary (s : String) (c : Name) : MetaM Unit := do
    if let some idx := env.getModuleIdxFor? c then
      let m := env.header.moduleNames[idx.toNat]!
      if [`Problem, `Spec, `Coding, `Proof].contains m.getRoot then
        throwError "the claim `{s}` resolves to {c}, which is declared in the file {m}, not in the library"
  for s in claimTerms do
    let stx ← match Parser.runParserCategory env `term s with
      | .ok stx => pure stx
      | .error e => throwError "the claim `{s}` is not a term: {e}"
    for n in idents stx do
      -- every declaration that the identifier may stand for, with what is
      -- left of it as a field access (`NP.Hard` is `ComplexityClass.Hard NP`)
      let cands ← resolveGlobalName n
      if cands.isEmpty then throwError "the claim `{s}`: unknown identifier {n}"
      for (c, fields) in cands do
        ofLibrary s c
        match fields with
        | [] => pure ()
        | [f] =>
          let t ← whnfR (← inferType (← mkConstWithFreshMVarLevels c))
          let .const head _ := t.getAppFn
            | throwError "the claim `{s}`: {c} has no type in which to read .{f}"
          let full := head ++ Name.mkSimple f
          unless env.contains full do
            -- the declarations of that type whose name differs by case only
            let near := env.constants.fold (fun acc k _ =>
              if k.getPrefix == head && k.getString!.toLower == f.toLower then acc.push k.getString! else acc) #[]
            let hint := if near.isEmpty then "" else s!"; did you mean {", ".intercalate (near.toList.map (s!"{c}.{·}"))}?"
            throwError "the claim `{s}`: {c} is of type {head}, and {full} is not a declaration{hint}"
          ofLibrary s full
        | _ => throwError "the claim `{s}`: {n} is not understood ({c} followed by {fields})"
    IO.println s!"CLAIM OK {s}"
