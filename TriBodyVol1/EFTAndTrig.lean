import TriBodyVol1.Core

namespace TriBodyVol1

theorem knuth_twosum_algebraic_closure {R : Type u} [Lean.Grind.CommRing R]
    (a b s v ap da db e : R)
    (hap : ap = s - v) (hda : da = a - ap) (hdb : db = b - v) (he : e = da + db) :
    s + e = a + b := by
  grind

theorem knuth_twosum_exact_v_branch {R : Type u} [Lean.Grind.CommRing R]
    (a b s v ap da db e : R)
    (hv : v = s - a) (hap : ap = s - v)
    (hda : da = a - ap) (hdb : db = b - v) (he : e = da + db) :
    da = 0 ∧ db = a + b - s ∧ s + e = a + b := by
  grind

private theorem int_mul_abs_le_of_bounds (x y M : Int)
    (hx : -M ≤ x ∧ x ≤ M) (hy : -M ≤ y ∧ y ≤ M) :
    -(M * M) ≤ x * y ∧ x * y ≤ M * M := by
  have t1 : 0 ≤ (M - x) * (M - y) := Int.mul_nonneg (by omega) (by omega)
  have t2 : 0 ≤ (M + x) * (M + y) := Int.mul_nonneg (by omega) (by omega)
  have t3 : 0 ≤ (M + x) * (M - y) := Int.mul_nonneg (by omega) (by omega)
  have t4 : 0 ≤ (M - x) * (M + y) := Int.mul_nonneg (by omega) (by omega)
  constructor
  · have e1 : (M + x) * (M + y) + (M - x) * (M - y) = 2 * (M * M + x * y) := by grind
    omega
  · have e2 : (M + x) * (M - y) + (M - x) * (M + y) = 2 * (M * M - x * y) := by grind
    omega

theorem veltkamp_twoprod_53bit_exact (a b q_a q_b : Int)
    (ha : -((2 : Int)^53) < a ∧ a < (2 : Int)^53)
    (hb : -((2 : Int)^53) < b ∧ b < (2 : Int)^53)
    (hqa : -((2 : Int)^26) ≤ a - q_a * (2 : Int)^27 ∧ a - q_a * (2 : Int)^27 ≤ (2 : Int)^26)
    (hqb : -((2 : Int)^26) ≤ b - q_b * (2 : Int)^27 ∧ b - q_b * (2 : Int)^27 ≤ (2 : Int)^26) :
    let ah := q_a * (2 : Int)^27
    let al := a - ah
    let bh := q_b * (2 : Int)^27
    let bl := b - bh
    ah + al = a ∧ bh + bl = b ∧
    (-((2 : Int)^52) ≤ q_a * q_b ∧ q_a * q_b ≤ (2 : Int)^52) ∧
    (-((2 : Int)^52) ≤ q_a * bl ∧ q_a * bl ≤ (2 : Int)^52) ∧
    (-((2 : Int)^52) ≤ al * q_b ∧ al * q_b ≤ (2 : Int)^52) ∧
    (-((2 : Int)^52) ≤ al * bl ∧ al * bl ≤ (2 : Int)^52) ∧
    (∀ p : Int, p + (((ah * bh - p) + ah * bl + al * bh) + al * bl) = a * b) := by
  dsimp only
  have hqa_b : -((2 : Int)^26) ≤ q_a ∧ q_a ≤ (2 : Int)^26 := by omega
  have hqb_b : -((2 : Int)^26) ≤ q_b ∧ q_b ≤ (2 : Int)^26 := by omega
  have hm1 := int_mul_abs_le_of_bounds q_a q_b ((2 : Int)^26) hqa_b hqb_b
  have hm2 := int_mul_abs_le_of_bounds q_a (b - q_b * (2 : Int)^27) ((2 : Int)^26) hqa_b hqb
  have hm3 := int_mul_abs_le_of_bounds (a - q_a * (2 : Int)^27) q_b ((2 : Int)^26) hqa hqb_b
  have hm4 := int_mul_abs_le_of_bounds (a - q_a * (2 : Int)^27) (b - q_b * (2 : Int)^27) ((2 : Int)^26) hqa hqb
  have hpow : (2 : Int)^26 * (2 : Int)^26 = (2 : Int)^52 := by decide
  rw [hpow] at hm1 hm2 hm3 hm4
  refine ⟨by omega, by omega, hm1, hm2, hm3, hm4, ?_⟩
  intro p
  grind

theorem twoprod_concrete_pi_e_exact :
    let a : Int := 7074237752028440
    let b : Int := 6121026514868073
    let q_a : Int := 52707179
    let q_b : Int := 45605201
    let ah := q_a * (2 : Int)^27
    let al := a - ah
    let bh := q_b * (2 : Int)^27
    let bl := b - bh
    ah + al = a ∧ bh + bl = b ∧
    (-((2 : Int)^52) ≤ q_a * q_b ∧ q_a * q_b ≤ (2 : Int)^52) ∧
    (∀ p : Int, p + (((ah * bh - p) + ah * bl + al * bh) + al * bl) = a * b) := by
  have h := veltkamp_twoprod_53bit_exact 7074237752028440 6121026514868073 52707179 45605201
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2⟩

@[simp] def doubleAngleStep {R : Type u} [Sub R] [Mul R] [OfNat R 2] (sc : R × R) : R × R :=
  (2 * sc.1 * sc.2, sc.2 * sc.2 - sc.1 * sc.1)

@[simp] def quadDoubleAngle {R : Type u} [Sub R] [Mul R] [OfNat R 2] (sc : R × R) : R × R :=
  doubleAngleStep (doubleAngleStep (doubleAngleStep (doubleAngleStep sc)))

theorem sincos_double_step_norm {R : Type u} [Lean.Grind.CommRing R] (s c : R) :
    let sc' := doubleAngleStep (s, c)
    sc'.1 * sc'.1 + sc'.2 * sc'.2 = (s * s + c * c) * (s * s + c * c) := by
  dsimp only [doubleAngleStep]
  grind

private theorem sincos_double_unit {R : Type u} [Lean.Grind.CommRing R]
    (sc : R × R) (h : sc.1 * sc.1 + sc.2 * sc.2 = 1) :
    (doubleAngleStep sc).1 * (doubleAngleStep sc).1 +
    (doubleAngleStep sc).2 * (doubleAngleStep sc).2 = 1 := by
  have := sincos_double_step_norm sc.1 sc.2
  dsimp only [doubleAngleStep] at this ⊢
  grind

theorem sincos_quad_double_unit_preserve {R : Type u} [Lean.Grind.CommRing R]
    (s c : R) (hunit : s * s + c * c = 1) :
    let sc4 := quadDoubleAngle (s, c)
    sc4.1 * sc4.1 + sc4.2 * sc4.2 = 1 :=
  sincos_double_unit _ (sincos_double_unit _ (sincos_double_unit _ (sincos_double_unit (s, c) hunit)))

theorem signed_quadrant_mod4_range (k : Int) :
    let q := ((k % 4) + 4) % 4
    0 ≤ q ∧ q < 4 := by
  dsimp only
  omega

@[simp] def quadrantRotate {R : Type u} [Neg R] (q : Int) (s c : R) : R × R :=
  if q = 0 then (s, c) else if q = 1 then (c, -s) else if q = 2 then (-s, -c) else (-c, s)

theorem signed_quadrant_rotate_preserves_norm {R : Type u} [Lean.Grind.CommRing R]
    (k : Int) (s c : R) :
    let q := ((k % 4) + 4) % 4
    let sc' := quadrantRotate q s c
    sc'.1 * sc'.1 + sc'.2 * sc'.2 = s * s + c * c := by
  have hq : ((k % 4) + 4) % 4 = 0 ∨ ((k % 4) + 4) % 4 = 1 ∨
            ((k % 4) + 4) % 4 = 2 ∨ ((k % 4) + 4) % 4 = 3 := by omega
  rcases hq with h | h | h | h <;> simp only [quadrantRotate, h] <;> grind

theorem sincos_taylor_remainder_certified :
    ((355 : Rat) / 7232) ^ 16 / (fact 16 : Rat) < (55 : Rat) / 10 ^ 36 ∧
    (55 : Rat) / (10 ^ 36 : Rat) < (1 : Rat) / (2 ^ 106 : Rat) ∧
    ((355 : Rat) / 7232) ^ 17 / (fact 17 : Rat) < (16 : Rat) / 10 ^ 38 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem sincos_taylor_uniform_bound (rp : Rat)
    (hlo : -((355 : Rat) / 7232) ≤ rp) (hhi : rp ≤ (355 : Rat) / 7232) :
    0 ≤ rp ^ 16 / (fact 16 : Rat) ∧
    rp ^ 16 / (fact 16 : Rat) < (1 : Rat) / (2 ^ 106 : Rat) := by
  let b : Rat := (355 : Rat) / 7232
  have hb0 : 0 ≤ b := by decide +kernel
  have h2 : rp * rp ≤ b * b := rat_sq_le_of_bound hlo hhi
  have h2_0 : 0 ≤ rp * rp := by
    by_cases h0 : 0 ≤ rp
    · exact Rat.mul_nonneg h0 h0
    · have := Rat.mul_nonneg (by grind : 0 ≤ -rp) (by grind : 0 ≤ -rp); grind
  have h4 := rat_mul_le_mul h2_0 h2 (Rat.mul_nonneg hb0 hb0) h2
  have h4_0 : 0 ≤ (rp * rp) * (rp * rp) := Rat.mul_nonneg h2_0 h2_0
  have hb4_0 : 0 ≤ (b * b) * (b * b) := Rat.mul_nonneg (Rat.mul_nonneg hb0 hb0) (Rat.mul_nonneg hb0 hb0)
  have h8 := rat_mul_le_mul h4_0 h4 hb4_0 h4
  have h8_0 : 0 ≤ ((rp * rp) * (rp * rp)) * ((rp * rp) * (rp * rp)) := Rat.mul_nonneg h4_0 h4_0
  have hb8_0 : 0 ≤ ((b * b) * (b * b)) * ((b * b) * (b * b)) := Rat.mul_nonneg hb4_0 hb4_0
  have h16 := rat_mul_le_mul h8_0 h8 hb8_0 h8
  have hrp16 : rp ^ 16 = (((rp * rp) * (rp * rp)) * ((rp * rp) * (rp * rp))) *
                         (((rp * rp) * (rp * rp)) * ((rp * rp) * (rp * rp))) := by grind
  have hb16 : b ^ 16 = (((b * b) * (b * b)) * ((b * b) * (b * b))) *
                       (((b * b) * (b * b)) * ((b * b) * (b * b))) := by grind
  have hle16 : rp ^ 16 ≤ b ^ 16 := by rw [hrp16, hb16]; exact h16
  have hrp16_0 : 0 ≤ rp ^ 16 := by rw [hrp16]; exact Rat.mul_nonneg h8_0 h8_0
  have hf16 : (0 : Rat) < (fact 16 : Rat) := by decide +kernel
  have hdiv_nonneg : 0 ≤ rp ^ 16 / (fact 16 : Rat) := rat_div_nonneg hrp16_0 hf16
  have hdiv_le : rp ^ 16 / (fact 16 : Rat) ≤ b ^ 16 / (fact 16 : Rat) :=
    rat_div_le_of_mul_le hf16 hf16
      (rat_mul_le_mul hrp16_0 hle16 (by grind : (0 : Rat) ≤ (fact 16 : Rat)) (by grind))
  have ⟨ht1, ht2, _⟩ := sincos_taylor_remainder_certified
  exact ⟨hdiv_nonneg, by grind⟩

end TriBodyVol1
