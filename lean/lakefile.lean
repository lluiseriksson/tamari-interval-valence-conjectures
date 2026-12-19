import Lake
open Lake DSL

package tamari_valence where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib TamariValence where
  roots := #[`TamariValence]

lean_exe audit where
  root := `AuditAxioms
