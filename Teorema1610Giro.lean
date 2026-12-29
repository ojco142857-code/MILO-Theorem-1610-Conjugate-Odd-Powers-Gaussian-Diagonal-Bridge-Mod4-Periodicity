import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

namespace MILO.Mixto8175

/-!
# Teorema #1610 de MILO (`MILO.Mixto8175.giro`)

Extracto puro, fiel y autocontenido del Teorema `#1610` del Índice Maestro de MILO,
procedente de `FORMAL_N3/EnlaceMixto_8_175.lean` (Sección 8.175, líneas 175–188).

En el anillo de enteros gaussianos `Par := QuadraticAlgebra ℤ (-1) 0`, certifica para todo
`j : ℕ` la existencia de `c, d : ℤ` con `|c| = |d| = 2 ^ j` tales que
`(1 + i) ^ (2 * j + 1) = ⟨c, d⟩` y `(1 - i) ^ (2 * j + 1) = ⟨c, -d⟩`.
-/

abbrev Par := QuadraticAlgebra ℤ (-1) 0

/-- **Teorema #1610 de MILO (`MILO.Mixto8175.giro`):**
Potencias impares conjugadas de `1 ± i` en `ℤ[i]` con coordenadas de magnitud exacta `2 ^ j`. -/
theorem giro (j : ℕ) :
    ∃ c d : ℤ, c.natAbs = 2 ^ j ∧ d.natAbs = 2 ^ j ∧
    (⟨1, 1⟩ : Par) ^ (2 * j + 1) = ⟨c, d⟩ ∧
    (⟨1, -1⟩ : Par) ^ (2 * j + 1) = ⟨c, -d⟩ := by
  induction j with
  | zero => exact ⟨1, 1, rfl, rfl, by norm_num, by norm_num⟩
  | succ j ih =>
    obtain ⟨c, d, hc, hd, he, hf⟩ := ih
    refine ⟨-2 * d, 2 * c, ?_, ?_, ?_, ?_⟩
    · rw [Int.natAbs_mul, hd, pow_succ, mul_comm]; rfl
    · rw [Int.natAbs_mul, hc, pow_succ, mul_comm]; rfl
    · rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega, pow_add, he, sq]
      apply QuadraticAlgebra.ext <;> simp <;> ring
    · rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega, pow_add, hf, sq]
      apply QuadraticAlgebra.ext <;> simp <;> ring

#print axioms giro

end MILO.Mixto8175
