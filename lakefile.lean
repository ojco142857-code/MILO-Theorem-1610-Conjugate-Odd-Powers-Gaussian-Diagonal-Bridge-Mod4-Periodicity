import Lake
open Lake DSL

package «Teorema1610Giro» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema1610Giro» where
  roots := #[`Teorema1610Giro, `Teorema1610GiroVerificado]
