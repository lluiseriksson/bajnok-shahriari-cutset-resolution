import Lake
open Lake DSL

package «bajnok_shahriari» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib «BajnokShahriari» where

lean_exe «audit_axioms» where
  root := `AuditAxioms
