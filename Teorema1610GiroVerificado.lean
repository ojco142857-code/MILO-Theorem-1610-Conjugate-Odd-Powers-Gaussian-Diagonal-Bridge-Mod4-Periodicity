import Teorema1610Giro

namespace MILO.Mixto8175

/-!
# Verificación estructural y motores del Teorema #1610 de MILO (`MILO.Mixto8175.giro`)

Contiene cuatro motores independientes y el Teorema Maestro:
1. `motor1_puente_diagonal_1610`: puente geométrico de la Sección 8.175 (`diagonal`):
   para todo `z : Par` y `j : ℕ`, existe `w : Par` de norma `2 * N(z)` y parte real
   `z.re ± z.im` tal que `|(w^(2*j+1)).re| = 2^j * (|(z^(2*j+1)).re| + |(z^(2*j+1)).im|)`.
2. `motor2_periodicidad_signos_mod4_1610`: fórmulas cerradas exactas de `(1 + i)^(2*j+1)`
   en las cuatro clases módulo `4` (`j = 4k, 4k+1, 4k+2, 4k+3`), basadas en `(1 + i)^8 = ⟨16, 0⟩`.
3. `motor3_contraste_exponentes_pares_1610`: contraste exacto con exponentes pares:
   `(1 + i)^(4k) = ⟨(-4)^k, 0⟩` (parte imaginaria nula) y `(1 + i)^(4k+2) = ⟨0, 2*(-4)^k⟩`
   (parte real nula), explicando por qué `giro` exige exponentes impares `2*j+1`.
4. `motor4_unicidad_norma_y_testigos_1610`: unicidad del par `(c, d)`, norma exacta
   `c^2 + d^2 = 2^(2*j+1)`, y tabla explícita de los cinco primeros valores (`j = 0, 1, 2, 3, 4`).
5. `teorema_1610_maestro_giro`: conjunción maestra del Teorema `#1610` y los cuatro motores.
-/

private theorem triangular_aux (x y : ℤ) :
    (x + y).natAbs = x.natAbs + y.natAbs ∨ (x - y).natAbs = x.natAbs + y.natAbs := by
  omega

/-- **Motor 1 (Puente geométrico `diagonal` de la Sección 8.175):**
Usando `giro j`, toda base gaussiana `z` admite un giro `w = (1 ± i) * z` de norma `2 * N(z)`
cuya potencia `(2*j+1)`-ésima tiene parte real de magnitud exacta
`2^j * (|(z^(2*j+1)).re| + |(z^(2*j+1)).im|)`. -/
theorem motor1_puente_diagonal_1610 (z : Par) (j : ℕ) :
    ∃ w : Par, (w ^ (2 * j + 1)).re.natAbs =
        2 ^ j * ((z ^ (2 * j + 1)).re.natAbs + (z ^ (2 * j + 1)).im.natAbs) ∧
      w.re.natAbs ^ 2 + w.im.natAbs ^ 2 = 2 * (z.re.natAbs ^ 2 + z.im.natAbs ^ 2) ∧
      (w.re = z.re - z.im ∨ w.re = z.re + z.im) := by
  obtain ⟨c, d, hc, hd, h1, h2⟩ := giro j
  let x := (z ^ (2 * j + 1)).re
  let y := (z ^ (2 * j + 1)).im
  have h0 := triangular_aux (c * x) (d * y)
  rw [Int.natAbs_mul, Int.natAbs_mul d, hc, hd, ← mul_add] at h0
  have hs : ∀ a b : ℤ, (a - b).natAbs ^ 2 + (a + b).natAbs ^ 2 = 2 * (a.natAbs ^ 2 + b.natAbs ^ 2) := by
    intro a b
    apply Int.ofNat_inj.mp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natAbs_pow_two]
    ring
  rcases h0 with h | h
  · refine ⟨(⟨1, -1⟩ : Par) * z, ?_, ?_, Or.inr ?_⟩
    · rw [mul_pow, h2, QuadraticAlgebra.re_mul]
      dsimp [x, y] at h
      convert h using 2
      ring
    · have ha : ((⟨1, -1⟩ : Par) * z).re = z.re + z.im := by simp
      have hb : ((⟨1, -1⟩ : Par) * z).im = -(z.re - z.im) := by simp; ring
      rw [ha, hb, Int.natAbs_neg, add_comm, hs]
    · simp
  · refine ⟨(⟨1, 1⟩ : Par) * z, ?_, ?_, Or.inl ?_⟩
    · rw [mul_pow, h1, QuadraticAlgebra.re_mul]
      dsimp [x, y] at h
      convert h using 2
      ring
    · have ha : ((⟨1, 1⟩ : Par) * z).re = z.re - z.im := by simp [sub_eq_add_neg]
      have hb : ((⟨1, 1⟩ : Par) * z).im = z.re + z.im := by simp [add_comm]
      rw [ha, hb, hs]
    · simp [sub_eq_add_neg]

private theorem pow_four_one_add_i (k : ℕ) :
    (⟨1, 1⟩ : Par) ^ (4 * k) = ⟨(-4 : ℤ) ^ k, 0⟩ := by
  induction k with
  | zero =>
    apply QuadraticAlgebra.ext <;> rfl
  | succ k ih =>
    have h4 : (⟨1, 1⟩ : Par) ^ 4 = ⟨-4, 0⟩ := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
      apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
    rw [show 4 * (k + 1) = 4 * k + 4 by omega, pow_add, ih, h4]
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, pow_succ] <;> ring

private theorem pow_eight_one_add_i (k : ℕ) :
    (⟨1, 1⟩ : Par) ^ (8 * k) = ⟨(2 : ℤ) ^ (4 * k), 0⟩ := by
  have h1 : (⟨1, 1⟩ : Par) ^ (8 * k) = (⟨1, 1⟩ : Par) ^ (4 * (2 * k)) := by
    rw [show 8 * k = 4 * (2 * k) by omega]
  rw [h1, pow_four_one_add_i (2 * k)]
  apply QuadraticAlgebra.ext
  · simp only [show (-4 : ℤ) ^ (2 * k) = (2 : ℤ) ^ (4 * k) by
      rw [pow_mul, show (-4 : ℤ) ^ 2 = (2 : ℤ) ^ 4 by norm_num, ← pow_mul]]
  · rfl

/-- **Motor 2 (Ley cerrada de periodicidad de signos módulo `4`):**
Para todo `k : ℕ`, las potencias impares `(1 + i)^(2*j+1)` tienen fórmulas cerradas exactas
según `j mod 4`:
- `j = 4k`     : `⟨ 2^(4k),    2^(4k)⟩`,
- `j = 4k + 1` : `⟨-2^(4k+1),  2^(4k+1)⟩`,
- `j = 4k + 2` : `⟨-2^(4k+2), -2^(4k+2)⟩`,
- `j = 4k + 3` : `⟨ 2^(4k+3), -2^(4k+3)⟩`. -/
theorem motor2_periodicidad_signos_mod4_1610 (k : ℕ) :
    (⟨1, 1⟩ : Par) ^ (8 * k + 1) = ⟨(2 : ℤ) ^ (4 * k), (2 : ℤ) ^ (4 * k)⟩ ∧
    (⟨1, 1⟩ : Par) ^ (8 * k + 3) = ⟨-((2 : ℤ) ^ (4 * k + 1)), (2 : ℤ) ^ (4 * k + 1)⟩ ∧
    (⟨1, 1⟩ : Par) ^ (8 * k + 5) = ⟨-((2 : ℤ) ^ (4 * k + 2)), -((2 : ℤ) ^ (4 * k + 2))⟩ ∧
    (⟨1, 1⟩ : Par) ^ (8 * k + 7) = ⟨(2 : ℤ) ^ (4 * k + 3), -((2 : ℤ) ^ (4 * k + 3))⟩ := by
  have h8 := pow_eight_one_add_i k
  have h1 : (⟨1, 1⟩ : Par) ^ 1 = ⟨1, 1⟩ := by norm_num
  have h3 : (⟨1, 1⟩ : Par) ^ 3 = ⟨-2, 2⟩ := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, sq]
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, pow_one] <;> ring
  have h5 : (⟨1, 1⟩ : Par) ^ 5 = ⟨-4, -4⟩ := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, h3, sq]
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
  have h7 : (⟨1, 1⟩ : Par) ^ 7 = ⟨8, -8⟩ := by
    rw [show (7 : ℕ) = 5 + 2 by rfl, pow_add, h5, sq]
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pow_add, h8, h1]
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
  · rw [pow_add, h8, h3]
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, pow_succ] <;> ring
  · rw [pow_add, h8, h5]
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, pow_add] <;> ring
  · rw [pow_add, h8, h7]
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, pow_add] <;> ring

/-- **Motor 3 (Contraste exacto con exponentes pares):**
En exponentes pares, una de las dos coordenadas de `(1 + i)^(2m)` se anula idénticamente:
- `(1 + i)^(4k) = ⟨(-4)^k, 0⟩` (imaginaria nula),
- `(1 + i)^(4k+2) = ⟨0, 2 * (-4)^k⟩` (real nula).
En consecuencia, `giro` exige necesariamente exponentes impares `2*j+1`. -/
theorem motor3_contraste_exponentes_pares_1610 (k : ℕ) :
    (⟨1, 1⟩ : Par) ^ (4 * k) = ⟨(-4 : ℤ) ^ k, 0⟩ ∧
    (⟨1, 1⟩ : Par) ^ (4 * k + 2) = ⟨0, 2 * (-4 : ℤ) ^ k⟩ := by
  refine ⟨pow_four_one_add_i k, ?_⟩
  have h2 : (⟨1, 1⟩ : Par) ^ 2 = ⟨0, 2⟩ := by
    rw [sq]
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
  rw [pow_add, pow_four_one_add_i k, h2]
  apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring

/-- **Motor 4 (Unicidad, norma exacta `2^(2*j+1)` y testigos `j = 0..4`):**
1. El par `(c, d)` de `giro j` es único y satisface `c^2 + d^2 = 2^(2*j+1)`.
2. Testigos exactos para `j = 0, 1, 2, 3, 4`:
   `(1+i)^1 = ⟨1,1⟩`, `(1+i)^3 = ⟨-2,2⟩`, `(1+i)^5 = ⟨-4,-4⟩`, `(1+i)^7 = ⟨8,-8⟩`, `(1+i)^9 = ⟨16,16⟩`. -/
theorem motor4_unicidad_norma_y_testigos_1610 :
    (∀ (j : ℕ) (c₁ d₁ c₂ d₂ : ℤ),
      (⟨1, 1⟩ : Par) ^ (2 * j + 1) = ⟨c₁, d₁⟩ →
      (⟨1, 1⟩ : Par) ^ (2 * j + 1) = ⟨c₂, d₂⟩ →
      c₁ = c₂ ∧ d₁ = d₂) ∧
    (∀ (j : ℕ) (c d : ℤ), c.natAbs = 2 ^ j → d.natAbs = 2 ^ j →
      c ^ 2 + d ^ 2 = (2 : ℤ) ^ (2 * j + 1)) ∧
    ((⟨1, 1⟩ : Par) ^ 1 = ⟨1, 1⟩ ∧
      (⟨1, 1⟩ : Par) ^ 3 = ⟨-2, 2⟩ ∧
      (⟨1, 1⟩ : Par) ^ 5 = ⟨-4, -4⟩ ∧
      (⟨1, 1⟩ : Par) ^ 7 = ⟨8, -8⟩ ∧
      (⟨1, 1⟩ : Par) ^ 9 = ⟨16, 16⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j c₁ d₁ c₂ d₂ h1 h2
    have heq : (⟨c₁, d₁⟩ : Par) = ⟨c₂, d₂⟩ := h1.symm.trans h2
    exact ⟨congrArg QuadraticAlgebra.re heq, congrArg QuadraticAlgebra.im heq⟩
  · intro j c d hc hd
    have hcsq : c ^ 2 = ((2 ^ j : ℕ) : ℤ) ^ 2 := by
      rw [← Int.natAbs_pow_two, hc]
    have hdsq : d ^ 2 = ((2 ^ j : ℕ) : ℤ) ^ 2 := by
      rw [← Int.natAbs_pow_two, hd]
    rw [hcsq, hdsq]
    push_cast
    rw [← two_mul, ← pow_mul, mul_comm j 2, pow_succ, mul_comm]
  · have hm0 := motor2_periodicidad_signos_mod4_1610 0
    have hm1 := motor2_periodicidad_signos_mod4_1610 1
    exact ⟨by simp, by simpa using hm0.2.1, by simpa using hm0.2.2.1,
      by simpa using hm0.2.2.2, by simpa using hm1.1⟩

/-- **Teorema Maestro del Teorema #1610 de MILO (`MILO.Mixto8175.giro`):**
Reúne `giro` junto con sus cuatro motores estructurales. -/
theorem teorema_1610_maestro_giro :
    (∀ j : ℕ, ∃ c d : ℤ, c.natAbs = 2 ^ j ∧ d.natAbs = 2 ^ j ∧
      (⟨1, 1⟩ : Par) ^ (2 * j + 1) = ⟨c, d⟩ ∧
      (⟨1, -1⟩ : Par) ^ (2 * j + 1) = ⟨c, -d⟩) ∧
    (∀ (z : Par) (j : ℕ), ∃ w : Par,
      (w ^ (2 * j + 1)).re.natAbs =
        2 ^ j * ((z ^ (2 * j + 1)).re.natAbs + (z ^ (2 * j + 1)).im.natAbs) ∧
      w.re.natAbs ^ 2 + w.im.natAbs ^ 2 = 2 * (z.re.natAbs ^ 2 + z.im.natAbs ^ 2) ∧
      (w.re = z.re - z.im ∨ w.re = z.re + z.im)) ∧
    (∀ k : ℕ, (⟨1, 1⟩ : Par) ^ (4 * k) = ⟨(-4 : ℤ) ^ k, 0⟩ ∧
      (⟨1, 1⟩ : Par) ^ (4 * k + 2) = ⟨0, 2 * (-4 : ℤ) ^ k⟩) ∧
    (∀ (j : ℕ) (c d : ℤ), c.natAbs = 2 ^ j → d.natAbs = 2 ^ j →
      c ^ 2 + d ^ 2 = (2 : ℤ) ^ (2 * j + 1)) :=
  ⟨giro, motor1_puente_diagonal_1610, motor3_contraste_exponentes_pares_1610,
   motor4_unicidad_norma_y_testigos_1610.2.1⟩

#print axioms giro
#print axioms motor1_puente_diagonal_1610
#print axioms motor2_periodicidad_signos_mod4_1610
#print axioms motor3_contraste_exponentes_pares_1610
#print axioms motor4_unicidad_norma_y_testigos_1610
#print axioms teorema_1610_maestro_giro

end MILO.Mixto8175
