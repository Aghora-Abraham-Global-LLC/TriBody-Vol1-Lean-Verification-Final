import TriBodyVol1.Core

namespace TriBodyVol1

def yoshidaW1 : Q2Cbrt := ⟨4 / 6, 2 / 6, 1 / 6⟩
def yoshidaW0 : Q2Cbrt := ⟨1, 0, 0⟩ - (2 : Q2Cbrt) * yoshidaW1

theorem q2cbrt_alpha_cubed : Q2Cbrt.cbrt2 ^ 3 = (2 : Q2Cbrt) := by decide +kernel
theorem q2cbrt_w1_inv : ((2 : Q2Cbrt) - Q2Cbrt.cbrt2) * yoshidaW1 = 1 := by decide +kernel
theorem q2cbrt_order1_sum : (2 : Q2Cbrt) * yoshidaW1 + yoshidaW0 = 1 := by decide +kernel
theorem q2cbrt_order3_zero : (2 : Q2Cbrt) * (yoshidaW1 ^ 3) + (yoshidaW0 ^ 3) = 0 := by decide +kernel

theorem newton_cbrt_field_identity {K : Type u} [Lean.Grind.Field K]
    (h3 : (3 : K) ≠ 0) (x y : K) (hy : y ≠ 0) :
    ((2 * y * y * y + x) / (3 * y * y)) ^ 3 - x =
    ((y * y * y - x) ^ 2 * (8 * y * y * y + x)) / (27 * (y ^ 6)) := by
  have h27 : (27 : K) ≠ 0 := by
    have : (27 : K) = 3 * (3 * 3) := by grind
    rw [this]; exact field_mul_ne_zero h3 (field_mul_ne_zero h3 h3)
  have hy2 : y * y ≠ 0 := field_mul_ne_zero hy hy
  have hy6 : y ^ 6 ≠ 0 := by
    have : y ^ 6 = (y * y) * (y * y) * (y * y) := by grind
    rw [this]; exact field_mul_ne_zero (field_mul_ne_zero hy2 hy2) hy2
  have h3y2 : 3 * y * y ≠ 0 := field_mul_ne_zero (field_mul_ne_zero h3 hy) hy
  have h27y6 : 27 * (y ^ 6) ≠ 0 := field_mul_ne_zero h27 hy6
  grind

theorem newton_cbrt_rel_error_identity {K : Type u} [Lean.Grind.Field K]
    (h3 : (3 : K) ≠ 0) (d : K) (hd : 1 + d ≠ 0) :
    ((2 * (1 + d) + ((1 + d) ^ 2)⁻¹) / 3) - 1 =
    (d * d * (3 + 2 * d)) / (3 * (1 + d) * (1 + d)) := by
  have hsq : (1 + d) ^ 2 ≠ 0 := by
    have : (1 + d) ^ 2 = (1 + d) * (1 + d) := by grind
    rw [this]; exact field_mul_ne_zero hd hd
  have hden : 3 * (1 + d) * (1 + d) ≠ 0 := field_mul_ne_zero (field_mul_ne_zero h3 hd) hd
  grind

def nr2 (y : Rat) : Rat := (2 * y * y * y + 2) / (3 * y * y)

theorem cbrt_nr2_preserves_ge_one (y : Rat) (hy : 1 ≤ y) : 1 ≤ nr2 y := by
  have hy_pos : 0 < y := by grind
  have hy2_pos : 0 < 3 * y * y := Rat.mul_pos (Rat.mul_pos (by decide +kernel) hy_pos) hy_pos
  have hprod := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ y - 1) (by grind : 0 ≤ y - 1))
    (by grind : 0 ≤ 2 * y + 1)
  have hid : 2 * y * y * y + 2 - 3 * y * y = (y - 1) * (y - 1) * (2 * y + 1) + 1 := by grind
  unfold nr2
  have := rat_div_le_of_mul_le (by decide +kernel : (0 : Rat) < 1) hy2_pos
    (by grind : 1 * (3 * y * y) ≤ (2 * y * y * y + 2) * 1)
  grind

theorem cbrt_nr2_contraction_band (y : Rat)
    (hlo : (7 : Rat) / 4 ≤ y ^ 3) (hhi : y ^ 3 ≤ (201 : Rat) / 100) (hy : y ≠ 0) :
    0 ≤ (nr2 y) ^ 3 - 2 ∧
    (nr2 y) ^ 3 - 2 ≤ ((1 : Rat) / 4) * ((y ^ 3 - 2) * (y ^ 3 - 2)) := by
  have hid := newton_cbrt_field_identity (K := Rat) (by decide +kernel) 2 y hy
  have hid' : (nr2 y) ^ 3 - 2 =
      ((y ^ 3 - 2) * (y ^ 3 - 2) * (8 * y ^ 3 + 2)) / (27 * y ^ 6) := by unfold nr2; grind
  have hy6_ge : (49 : Rat) / 16 ≤ y ^ 6 := by
    have := rat_mul_le_mul (by decide +kernel) hlo (by grind) hlo
    have heq6 : y ^ 6 = y ^ 3 * y ^ 3 := by grind
    grind
  have hden_pos : 0 < 27 * y ^ 6 := by grind
  have hfac_nonneg : 0 ≤ (8 * y ^ 3 + 2) / (27 * y ^ 6) := rat_div_nonneg (by grind) hden_pos
  have hfac_le : (8 * y ^ 3 + 2) / (27 * y ^ 6) ≤ (1 : Rat) / 4 :=
    rat_div_le_of_mul_le hden_pos (by decide +kernel) (by grind)
  have hsq_nonneg : 0 ≤ (y ^ 3 - 2) * (y ^ 3 - 2) := by
    by_cases h0 : 0 ≤ y ^ 3 - 2
    · exact Rat.mul_nonneg h0 h0
    · have := Rat.mul_nonneg (by grind : 0 ≤ -(y ^ 3 - 2)) (by grind : 0 ≤ -(y ^ 3 - 2)); grind
  have hfac_prod : ((y ^ 3 - 2) * (y ^ 3 - 2)) * ((8 * y ^ 3 + 2) / (27 * y ^ 6)) ≤
      ((y ^ 3 - 2) * (y ^ 3 - 2)) * ((1 : Rat) / 4) :=
    rat_mul_le_mul hsq_nonneg (by grind) (by decide +kernel) hfac_le
  have hnonneg := Rat.mul_nonneg hsq_nonneg hfac_nonneg
  have hreass : ((y ^ 3 - 2) * (y ^ 3 - 2) * (8 * y ^ 3 + 2)) / (27 * y ^ 6) =
      ((y ^ 3 - 2) * (y ^ 3 - 2)) * ((8 * y ^ 3 + 2) / (27 * y ^ 6)) := by grind
  rw [hid', hreass]; exact ⟨hnonneg, by grind⟩

def cbrt2Seed53 : Rat := (5674179970822795 : Rat) / 4503599627370496

theorem cbrt2_106bit_from_seed53_certified :
    let y1 := nr2 cbrt2Seed53
    0 ≤ y1 ^ 3 - 2 ∧ y1 ^ 3 - 2 < (1 : Rat) / 10 ^ 32 ∧ y1 ^ 3 - 2 < (1 : Rat) / 2 ^ 106 := by
  have he0 : 0 ≤ cbrt2Seed53 ^ 3 - 2 := by decide +kernel
  have he1 : cbrt2Seed53 ^ 3 - 2 < (2 : Rat) / 10 ^ 16 := by decide +kernel
  have ⟨hc0, hc1⟩ := cbrt_nr2_contraction_band cbrt2Seed53
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hsq : (cbrt2Seed53 ^ 3 - 2) * (cbrt2Seed53 ^ 3 - 2) <
      ((2 : Rat) / 10 ^ 16) * ((2 : Rat) / 10 ^ 16) := by
    have hmul : (cbrt2Seed53 ^ 3 - 2) * (cbrt2Seed53 ^ 3 - 2) ≤
        ((2 : Rat) / 10 ^ 16) * ((2 : Rat) / 10 ^ 16) :=
      rat_mul_le_mul he0 (by grind) (by decide +kernel) (by grind)
    have hneq : (cbrt2Seed53 ^ 3 - 2) * (cbrt2Seed53 ^ 3 - 2) ≠
        ((2 : Rat) / 10 ^ 16) * ((2 : Rat) / 10 ^ 16) := by
      intro heq
      have hpos := Rat.mul_pos (by grind : 0 < (2 : Rat) / 10 ^ 16 - (cbrt2Seed53 ^ 3 - 2))
        (by grind : 0 < (2 : Rat) / 10 ^ 16 + (cbrt2Seed53 ^ 3 - 2))
      grind
    grind
  have hcmp : ((1 : Rat) / 4) * (((2 : Rat) / 10 ^ 16) * ((2 : Rat) / 10 ^ 16)) = (1 : Rat) / 10 ^ 32 := by
    decide +kernel
  have hpow106 : (1 : Rat) / 10 ^ 32 < (1 : Rat) / 2 ^ 106 := by decide +kernel
  exact ⟨hc0, by grind, by grind⟩

theorem cbrt_nr2_contraction_above2 (y : Rat)
    (hlo : 2 ≤ y ^ 3) (hhi : y ^ 3 ≤ (201 : Rat) / 100) (hy : y ≠ 0) :
    0 ≤ (nr2 y) ^ 3 - 2 ∧
    (nr2 y) ^ 3 - 2 ≤ ((1 : Rat) / 5) * ((y ^ 3 - 2) * (y ^ 3 - 2)) := by
  have hid := newton_cbrt_field_identity (K := Rat) (by decide +kernel) 2 y hy
  have hid' : (nr2 y) ^ 3 - 2 =
      ((y ^ 3 - 2) * (y ^ 3 - 2) * (8 * y ^ 3 + 2)) / (27 * y ^ 6) := by unfold nr2; grind
  have hy6_ge : 4 ≤ y ^ 6 := by
    have := rat_mul_le_mul (by decide +kernel) hlo (by grind) hlo
    have heq6 : y ^ 6 = y ^ 3 * y ^ 3 := by grind
    grind
  have hden_pos : 0 < 27 * y ^ 6 := by grind
  have hfac_nonneg : 0 ≤ (8 * y ^ 3 + 2) / (27 * y ^ 6) := rat_div_nonneg (by grind) hden_pos
  have hfac_le : (8 * y ^ 3 + 2) / (27 * y ^ 6) ≤ (1 : Rat) / 5 :=
    rat_div_le_of_mul_le hden_pos (by decide +kernel) (by grind)
  have hsq_nonneg : 0 ≤ (y ^ 3 - 2) * (y ^ 3 - 2) := by
    by_cases h0 : 0 ≤ y ^ 3 - 2
    · exact Rat.mul_nonneg h0 h0
    · have := Rat.mul_nonneg (by grind : 0 ≤ -(y ^ 3 - 2)) (by grind : 0 ≤ -(y ^ 3 - 2)); grind
  have hfac_prod : ((y ^ 3 - 2) * (y ^ 3 - 2)) * ((8 * y ^ 3 + 2) / (27 * y ^ 6)) ≤
      ((y ^ 3 - 2) * (y ^ 3 - 2)) * ((1 : Rat) / 5) :=
    rat_mul_le_mul hsq_nonneg (by grind) (by decide +kernel) hfac_le
  have hnonneg := Rat.mul_nonneg hsq_nonneg hfac_nonneg
  have hreass : ((y ^ 3 - 2) * (y ^ 3 - 2) * (8 * y ^ 3 + 2)) / (27 * y ^ 6) =
      ((y ^ 3 - 2) * (y ^ 3 - 2)) * ((8 * y ^ 3 + 2) / (27 * y ^ 6)) := by grind
  rw [hid', hreass]; exact ⟨hnonneg, by grind⟩

theorem cbrt2_4step_from_5_over_4_certified :
    let y4 := nr2 (nr2 (nr2 (nr2 (5 / 4))))
    0 ≤ y4 ^ 3 - 2 ∧ y4 ^ 3 - 2 < (1 : Rat) / 10 ^ 32 ∧ y4 ^ 3 - 2 < (1 : Rat) / 2 ^ 106 := by
  have hy1_eq : nr2 (5 / 4) = 63 / 50 := by decide +kernel
  have hy1_err : ((63 : Rat) / 50) ^ 3 - 2 ≤ (38 : Rat) / 10 ^ 5 := by decide +kernel
  have ⟨hc2_0, hc2_1⟩ := cbrt_nr2_contraction_above2 (63 / 50) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hy2_err : (nr2 (63 / 50)) ^ 3 - 2 ≤ (29 : Rat) / 10 ^ 9 := by
    have hsq := rat_sq_le_of_bound (by grind) hy1_err
    have hnum : ((1 : Rat) / 5) * ((38 : Rat) / 10 ^ 5 * ((38 : Rat) / 10 ^ 5)) ≤ (29 : Rat) / 10 ^ 9 := by decide +kernel
    grind
  have hy2_1 := cbrt_nr2_preserves_ge_one (63 / 50) (by decide +kernel)
  have ⟨hc3_0, hc3_1⟩ := cbrt_nr2_contraction_above2 (nr2 (63 / 50)) (by grind) (by grind) (by grind)
  have hy3_err : (nr2 (nr2 (63 / 50))) ^ 3 - 2 ≤ (17 : Rat) / 10 ^ 17 := by
    have hsq := rat_sq_le_of_bound (by grind) hy2_err
    have hnum : ((1 : Rat) / 5) * ((29 : Rat) / 10 ^ 9 * ((29 : Rat) / 10 ^ 9)) ≤ (17 : Rat) / 10 ^ 17 := by decide +kernel
    grind
  have hy3_1 := cbrt_nr2_preserves_ge_one _ hy2_1
  have ⟨hc4_0, hc4_1⟩ := cbrt_nr2_contraction_above2 (nr2 (nr2 (63 / 50))) (by grind) (by grind) (by grind)
  have hy4_err : (nr2 (nr2 (nr2 (63 / 50)))) ^ 3 - 2 ≤ (6 : Rat) / 10 ^ 33 := by
    have hsq := rat_sq_le_of_bound (by grind) hy3_err
    have hnum : ((1 : Rat) / 5) * ((17 : Rat) / 10 ^ 17 * ((17 : Rat) / 10 ^ 17)) ≤ (6 : Rat) / 10 ^ 33 := by decide +kernel
    grind
  have h10_32 : (6 : Rat) / 10 ^ 33 < (1 : Rat) / 10 ^ 32 := by decide +kernel
  have hpow106 : (1 : Rat) / 10 ^ 32 < (1 : Rat) / 2 ^ 106 := by decide +kernel
  dsimp only; rw [hy1_eq]; exact ⟨hc4_0, by grind, by grind⟩

def ddCbrt2Exact : Rat :=
  (5674179970822795 : Rat) / 4503599627370496 - (2589933375300507 : Rat) / 10 ^ 32

theorem dd_cbrt2_constant_certified :
    -(1 : Rat) / 10 ^ 31 < ddCbrt2Exact ^ 3 - 2 ∧ ddCbrt2Exact ^ 3 - 2 < (1 : Rat) / 10 ^ 31 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem yoshida4_order_and_cbrt2_certified :
    (Q2Cbrt.cbrt2 ^ 3 = (2 : Q2Cbrt)) ∧ (((2 : Q2Cbrt) - Q2Cbrt.cbrt2) * yoshidaW1 = 1) ∧
    (2 * yoshidaW1 + yoshidaW0 = 1) ∧ (2 * (yoshidaW1 ^ 3) + (yoshidaW0 ^ 3) = 0) ∧
    (-(1 : Rat) / 10 ^ 31 < ddCbrt2Exact ^ 3 - 2 ∧ ddCbrt2Exact ^ 3 - 2 < (1 : Rat) / 10 ^ 31) ∧
    (0 ≤ (nr2 cbrt2Seed53) ^ 3 - 2 ∧ (nr2 cbrt2Seed53) ^ 3 - 2 < (1 : Rat) / 2 ^ 106) :=
  ⟨q2cbrt_alpha_cubed, q2cbrt_w1_inv, q2cbrt_order1_sum, q2cbrt_order3_zero,
   dd_cbrt2_constant_certified, cbrt2_106bit_from_seed53_certified.1,
   cbrt2_106bit_from_seed53_certified.2.2⟩

def loghLeap {K : Type u} [Lean.Grind.Field K] (r v : Vec3 K) (ds B0 r1 : K) : Vec3 K × Vec3 K :=
  let T0 := (1 / 2 : K) * sqNorm3 v; let h1 := (ds / 2) / (T0 + B0); let x1 := add3 r (smul3 h1 v)
  let U1 := 1 / r1; let kfac := ds / (U1 * r1 * (r1 * r1)); let v1 := sub3 v (smul3 kfac x1)
  let T1 := (1 / 2 : K) * sqNorm3 v1; let h2 := (ds / 2) / (T1 + B0); (add3 x1 (smul3 h2 v1), v1)

theorem mikkola_logh_leapfrog_reversible {K : Type u} [Lean.Grind.Field K]
    (r v : Vec3 K) (ds B0 r1 : K) :
    let st := loghLeap r v ds B0 r1
    loghLeap st.1 st.2 (-ds) B0 r1 = (r, v) := by
  unfold loghLeap
  refine Prod.ext (Vec3.ext ?_ ?_ ?_) (Vec3.ext ?_ ?_ ?_) <;>
    simp only [add3, sub3, smul3, sqNorm3, dot3] <;> grind

private theorem sq_add_smul {R : Type u} [Lean.Grind.CommRing R] (a b : Vec3 R) (c : R) :
    sqNorm3 (add3 a (smul3 c b)) = sqNorm3 a + 2 * c * dot3 a b + c * c * sqNorm3 b := by
  unfold sqNorm3 dot3 add3 smul3; grind

private theorem sq_sub_smul {R : Type u} [Lean.Grind.CommRing R] (a b : Vec3 R) (c : R) :
    sqNorm3 (sub3 a (smul3 c b)) = sqNorm3 a - 2 * c * dot3 a b + c * c * sqNorm3 b := by
  unfold sqNorm3 dot3 sub3 smul3; grind

private theorem dot_add_smul_r {R : Type u} [Lean.Grind.CommRing R] (a b : Vec3 R) (c : R) :
    dot3 (add3 a (smul3 c b)) b = dot3 a b + c * sqNorm3 b := by
  simp only [sqNorm3, dot3, add3, smul3]; grind

private theorem dot_sub_smul_l {R : Type u} [Lean.Grind.CommRing R] (a b : Vec3 R) (c : R) :
    dot3 a (sub3 b (smul3 c a)) = dot3 a b - c * sqNorm3 a := by
  simp only [sqNorm3, dot3, sub3, smul3]; grind

private theorem field_sq_eq_one_ne_neg_one {K : Type u} [Lean.Grind.Field K] {x : K}
    (hsq : x * x = 1) (hne : x ≠ -1) : x = 1 := by
  have h0 : (x - 1) * (x + 1) = 0 := by grind
  have hp : x + 1 ≠ 0 := by intro hz; apply hne; grind
  have hmul := congrArg (· * (x + 1)⁻¹) h0
  have hx1 : x - 1 = 0 := by grind
  grind

private theorem field_cancel_left {K : Type u} [Lean.Grind.Field K] {a x : K}
    (ha : a ≠ 0) (h : a * x = a) : x = 1 := by
  have := congrArg (a⁻¹ * ·) h
  grind

private theorem mul_sq_reassoc {R : Type u} [Lean.Grind.CommRing R] (a b c : R) :
    a * ((b * c) * (b * c)) = a * (b * b * (c * c)) := by grind

private theorem logh_final_4var {R : Type u} [Lean.Grind.CommRing R] (r0 r1sq ds V : R) :
    (r0 * (4 * r0 + 2 * ds * ds - ds * ds * r0 * V)) *
      (r0 * (4 * r0 + 2 * ds * ds - ds * ds * r0 * V)) +
    (r0 * (4 * r0 + 2 * ds * ds - ds * ds * r0 * V)) *
      (4 * r1sq - 4 * r0 * r0 - ds * ds * r0 * r0 * V) +
    (r0 * (4 * r0 + 2 * ds * ds - ds * ds * r0 * V)) * (2 * ds * ds * r0 * r0 * V) -
    4 * ds * ds * r0 * (r0 * (4 * r0 + 2 * ds * ds - ds * ds * r0 * V)) +
    ds * ds * r0 * (4 * r0 * r1sq * V -
      2 * (4 * r1sq - 4 * r0 * r0 - ds * ds * r0 * r0 * V) -
      4 * ds * ds * r0 * r0 * V + 4 * ds * ds * r0) =
    16 * r0 * r0 * r1sq := by
  grind

private theorem logh_ring_cancellation {R : Type u} [Lean.Grind.CommRing R]
    (r0 r1sq r2sq ds D V V1 T1B P : R)
    (hx1 : 4 * r1sq = 4 * r0 * r0 + 4 * ds * r0 * D + ds * ds * r0 * r0 * V)
    (hV1 : 2 * r1sq * V1 = 2 * r1sq * V - 4 * ds * D - 2 * ds * ds * r0 * V + 2 * ds * ds)
    (hT1B : 2 * r0 * T1B = r0 * V1 + 2 - r0 * V)
    (hP : 4 * P = 4 * r0 + 2 * ds * ds - ds * ds * r0 * V)
    (hx2 : 4 * r2sq * (T1B * T1B) =
      4 * r1sq * (T1B * T1B) + 4 * ds * T1B * D + 2 * ds * ds * r0 * T1B * V -
      4 * ds * ds * T1B + ds * ds * V1) :
    16 * r0 * r0 * r1sq * r2sq * (T1B * T1B) = 16 * r0 * r0 * r1sq := by
  have h1 : 4 * r0 * r1sq * T1B = 4 * r0 * P := by
    have ha : 2 * r0 * (2 * r1sq * T1B) = 2 * r1sq * (2 * r0 * T1B) := by
      clear hx1 hV1 hT1B hP hx2; grind
    rw [hT1B] at ha
    have hb : 4 * r0 * r1sq * T1B = r0 * (2 * r1sq * V1) + 4 * r1sq - 2 * r0 * r1sq * V := by
      clear hx1 hV1 hT1B hP hx2; grind
    rw [hV1] at hb
    clear ha hx2 hT1B hV1
    grind
  have h2 : 4 * r0 * ds * D = 4 * r1sq - 4 * r0 * r0 - ds * ds * r0 * r0 * V := by
    clear hV1 hT1B hP hx2 h1; grind
  have h3 : 4 * r0 * r1sq * V1 = 4 * r0 * r1sq * V - 2 * (4 * r0 * ds * D) -
      4 * ds * ds * r0 * r0 * V + 4 * ds * ds * r0 := by
    have hc := congrArg (2 * r0 * ·) hV1
    clear hx1 hT1B hP hx2 h1 h2 hV1
    grind
  have h4 := congrArg (4 * r0 * r0 * r1sq * ·) hx2
  have h4L : 4 * r0 * r0 * r1sq * (4 * r2sq * (T1B * T1B)) = 16 * r0 * r0 * r1sq * r2sq * (T1B * T1B) := by
    clear hx1 hV1 hT1B hP hx2 h1 h2 h3 h4; grind
  have h4R : 4 * r0 * r0 * r1sq * (4 * r1sq * (T1B * T1B) + 4 * ds * T1B * D +
      2 * ds * ds * r0 * T1B * V - 4 * ds * ds * T1B + ds * ds * V1) =
      (4 * r0 * r1sq * T1B) * (4 * r0 * r1sq * T1B) + (4 * r0 * r1sq * T1B) * (4 * r0 * ds * D) +
      (4 * r0 * r1sq * T1B) * (2 * ds * ds * r0 * r0 * V) - 4 * ds * ds * r0 * (4 * r0 * r1sq * T1B) +
      ds * ds * r0 * (4 * r0 * r1sq * V1) := by
    clear hx1 hV1 hT1B hP hx2 h1 h2 h3 h4 h4L; grind
  have hP' : 4 * r0 * P = r0 * (4 * P) := by
    clear hx1 hV1 hT1B hP hx2 h1 h2 h3 h4 h4L h4R; grind
  rw [h4L, h4R, h1, h3] at h4
  rw [h2, hP', hP] at h4
  exact h4.trans (logh_final_4var r0 r1sq ds V)
private theorem logh_poly_square_one {K : Type u} [Lean.Grind.Field K]
    (h2 : (2 : K) ≠ 0) (r0 r1 r2 ds D V B0 V1 T1B : K)
    (hr0 : r0 ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (hB0 : B0 = 1 / r0 - (1 / 2 : K) * V)
    (hx1 : r1 * r1 = r0 * r0 + ds * r0 * D + ds * ds * r0 * r0 * V / 4)
    (hT1B : T1B = (1 / 2 : K) * V1 + B0)
    (hV1 : r1 * r1 * V1 = r1 * r1 * V - 2 * ds * (D + ds * r0 * V / 2) + ds * ds)
    (hx2 : r2 * r2 * (T1B * T1B) =
      r1 * r1 * (T1B * T1B) + ds * T1B * (D + ds * r0 * V / 2 - ds) + ds * ds * V1 / 4)
    (hsame : r2 * T1B ≠ -1) :
    (1 / 2 : K) * V1 - 1 / r2 = (1 / 2 : K) * V - 1 / r0 := by
  have h4 : (4 : K) ≠ 0 := by
    have h42 : (4 : K) = 2 * 2 := by grind
    rw [h42]; exact field_mul_ne_zero h2 h2
  have h16 : (16 : K) ≠ 0 := by
    have h16_4 : (16 : K) = 4 * 4 := by grind
    rw [h16_4]; exact field_mul_ne_zero h4 h4
  have hr12 : r1 * r1 ≠ 0 := field_mul_ne_zero hr1 hr1
  have h16r0 : 16 * r0 * r0 * (r1 * r1) ≠ 0 :=
    field_mul_ne_zero (field_mul_ne_zero (field_mul_ne_zero h16 hr0) hr0) hr12
  let P : K := r0 + ds * ds / 2 - ds * ds * r0 * V / 4
  have rx1 : 4 * (r1 * r1) = 4 * r0 * r0 + 4 * ds * r0 * D + ds * ds * r0 * r0 * V := by
    have := congrArg (4 * ·) hx1; grind
  have rV1 : 2 * (r1 * r1) * V1 = 2 * (r1 * r1) * V - 4 * ds * D - 2 * ds * ds * r0 * V + 2 * ds * ds := by
    have := congrArg (2 * ·) hV1; grind
  have rT1B : 2 * r0 * T1B = r0 * V1 + 2 - r0 * V := by
    have := congrArg (2 * r0 * ·) hT1B; rw [hB0] at this; grind
  have rP : 4 * P = 4 * r0 + 2 * ds * ds - ds * ds * r0 * V := by dsimp only [P]; grind
  have rx2 : 4 * (r2 * r2) * (T1B * T1B) =
      4 * (r1 * r1) * (T1B * T1B) + 4 * ds * T1B * D + 2 * ds * ds * r0 * T1B * V -
      4 * ds * ds * T1B + ds * ds * V1 := by
    have := congrArg (4 * ·) hx2; grind
  have hring := logh_ring_cancellation r0 (r1 * r1) (r2 * r2) ds D V V1 T1B P rx1 rV1 rT1B rP rx2
  have hsq : (r2 * T1B) * (r2 * T1B) = 1 := by
    clear rx1 rV1 rT1B rP rx2 hx1 hV1 hx2
    have h_assoc : 16 * r0 * r0 * (r1 * r1) * ((r2 * r2) * (T1B * T1B)) =
        16 * r0 * r0 * (r1 * r1) * (r2 * r2) * (T1B * T1B) := by grind
    have hmul : 16 * r0 * r0 * (r1 * r1) * ((r2 * T1B) * (r2 * T1B)) = 16 * r0 * r0 * (r1 * r1) := by
      rw [mul_sq_reassoc, h_assoc, hring]
    exact field_cancel_left h16r0 hmul
  have h1 := field_sq_eq_one_ne_neg_one hsq hsame
  have h1' : T1B = 1 / r2 := by clear rx1 rV1 rT1B rP rx2 hx1 hV1 hx2 hring hsq; grind
  rw [hT1B, hB0] at h1'
  clear rx1 rV1 rT1B rP rx2 hx1 hV1 hx2 hring hsq h1 hT1B hB0 hsame
  grind

private theorem helper_x1 {K : Type u} [Lean.Grind.Field K]
    (h2 : (2 : K) ≠ 0) (h4 : (4 : K) ≠ 0) (r0 ds D V : K) :
    r0 * r0 + 2 * (ds * r0 / 2) * D + (ds * r0 / 2) * (ds * r0 / 2) * V =
    r0 * r0 + ds * r0 * D + ds * ds * r0 * r0 * V / 4 := by grind

private theorem helper_V1 {K : Type u} [Lean.Grind.Field K]
    (h2 : (2 : K) ≠ 0) {R : K} (hR : R ≠ 0) (ds r0 D V : K) :
    R * (V - 2 * (ds / R) * (D + ds * r0 / 2 * V) + ds * (ds / R)) =
    R * V - 2 * ds * (D + ds * r0 * V / 2) + ds * ds := by grind

private theorem helper_x2 {K : Type u} [Lean.Grind.Field K]
    (h2 : (2 : K) ≠ 0) (h4 : (4 : K) ≠ 0) {T : K} (hT : T ≠ 0) (r1sq r2sq ds r0 D V V1 : K)
    (hx2 : r2sq = r1sq + 2 * ((ds / 2) / T) * (D + ds * r0 / 2 * V - ds) +
      ((ds / 2) / T) * ((ds / 2) / T) * V1) :
    r2sq * (T * T) = r1sq * (T * T) + ds * T * (D + ds * r0 * V / 2 - ds) + ds * ds * V1 / 4 := by grind

private theorem logh_scalar_core {K : Type u} [Lean.Grind.Field K]
    (h2 : (2 : K) ≠ 0) (r0 r1 r2 ds B0 D V : K)
    (hr0 : r0 ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (hB0 : B0 = 1 / r0 - (1 / 2 : K) * V)
    (hx1 : r1 * r1 = r0 * r0 + 2 * ((ds / 2) / (1 / r0)) * D +
      ((ds / 2) / (1 / r0)) * ((ds / 2) / (1 / r0)) * V)
    (hTB1 : (1 / 2 : K) * (V - 2 * (ds / (r1 * r1)) * (D + ((ds / 2) / (1 / r0)) * V) +
      (ds / (r1 * r1)) * (ds / (r1 * r1)) * (r1 * r1)) + B0 ≠ 0)
    (hx2 : r2 * r2 = r1 * r1 +
      2 * ((ds / 2) / ((1 / 2 : K) * (V - 2 * (ds / (r1 * r1)) * (D + ((ds / 2) / (1 / r0)) * V) +
        (ds / (r1 * r1)) * (ds / (r1 * r1)) * (r1 * r1)) + B0)) *
        (D + ((ds / 2) / (1 / r0)) * V - (ds / (r1 * r1)) * (r1 * r1)) +
      ((ds / 2) / ((1 / 2 : K) * (V - 2 * (ds / (r1 * r1)) * (D + ((ds / 2) / (1 / r0)) * V) +
        (ds / (r1 * r1)) * (ds / (r1 * r1)) * (r1 * r1)) + B0)) *
      ((ds / 2) / ((1 / 2 : K) * (V - 2 * (ds / (r1 * r1)) * (D + ((ds / 2) / (1 / r0)) * V) +
        (ds / (r1 * r1)) * (ds / (r1 * r1)) * (r1 * r1)) + B0)) *
        (V - 2 * (ds / (r1 * r1)) * (D + ((ds / 2) / (1 / r0)) * V) +
          (ds / (r1 * r1)) * (ds / (r1 * r1)) * (r1 * r1)))
    (hsame : r2 * ((1 / 2 : K) * (V - 2 * (ds / (r1 * r1)) * (D + ((ds / 2) / (1 / r0)) * V) +
      (ds / (r1 * r1)) * (ds / (r1 * r1)) * (r1 * r1)) + B0) ≠ -1) :
    (1 / 2 : K) * (V - 2 * (ds / (r1 * r1)) * (D + ((ds / 2) / (1 / r0)) * V) +
      (ds / (r1 * r1)) * (ds / (r1 * r1)) * (r1 * r1)) - 1 / r2 = (1 / 2 : K) * V - 1 / r0 := by
  have h4 : (4 : K) ≠ 0 := by
    have h42 : (4 : K) = 2 * 2 := by grind
    rw [h42]; exact field_mul_ne_zero h2 h2
  have hr12 : r1 * r1 ≠ 0 := field_mul_ne_zero hr1 hr1
  have hr0i : (1 / r0 : K) ≠ 0 := by
    intro hz
    have h1 : (1 / r0 : K) * r0 = 1 := by grind
    rw [hz] at h1; grind
  have hdx : (ds / 2) / (1 / r0) = ds * r0 / 2 := by grind
  have hk : (ds / (r1 * r1)) * (r1 * r1) = ds := by grind
  have hk2 : (ds / (r1 * r1)) * (ds / (r1 * r1)) * (r1 * r1) = ds * (ds / (r1 * r1)) := by grind
  rw [hdx] at hx1 hTB1 hx2 hsame ⊢
  rw [hk2] at hTB1 hx2 hsame ⊢
  rw [hk] at hx2
  let V1 : K := V - 2 * (ds / (r1 * r1)) * (D + ds * r0 / 2 * V) + ds * (ds / (r1 * r1))
  let T1B : K := (1 / 2 : K) * V1 + B0
  have hx1' := hx1.trans (helper_x1 h2 h4 r0 ds D V)
  have hV1 := helper_V1 h2 hr12 ds r0 D V
  have hx2' := helper_x2 h2 h4 hTB1 (r1 * r1) (r2 * r2) ds r0 D V V1 hx2
  exact logh_poly_square_one h2 r0 r1 r2 ds D V B0 V1 T1B hr0 hr1 hr2 hB0 hx1' rfl hV1 hx2' hsame
theorem mikkola_logh_two_body_exact_energy {K : Type u} [Lean.Grind.Field K]
    (h2 : (2 : K) ≠ 0) (r v : Vec3 K) (ds B0 r0 r1 r2 : K)
    (hr0 : r0 ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (hn0 : sqNorm3 r = r0 * r0) (hB0 : B0 = 1 / r0 - (1 / 2 : K) * sqNorm3 v)
    (hn1 : sqNorm3 (add3 r (smul3 ((ds / 2) / ((1 / 2 : K) * sqNorm3 v + B0)) v)) = r1 * r1)
    (hTB1 : (1 / 2 : K) * sqNorm3 (loghLeap r v ds B0 r1).2 + B0 ≠ 0)
    (hn2 : sqNorm3 (loghLeap r v ds B0 r1).1 = r2 * r2)
    (hsame : r2 * ((1 / 2 : K) * sqNorm3 (loghLeap r v ds B0 r1).2 + B0) ≠ -1) :
    let st := loghLeap r v ds B0 r1
    (1 / 2 : K) * sqNorm3 st.2 - 1 / r2 = (1 / 2 : K) * sqNorm3 v - 1 / r0 := by
  have hTB : (1 / 2 : K) * sqNorm3 v + B0 = 1 / r0 := by rw [hB0]; grind
  have hr12 : r1 * r1 ≠ 0 := field_mul_ne_zero hr1 hr1
  have hden1 : (1 / r1) * r1 * (r1 * r1) = r1 * r1 := by grind
  have hx1_eq : sqNorm3 (add3 r (smul3 ((ds / 2) / (1 / r0)) v)) = r1 * r1 := by rw [← hTB]; exact hn1
  have hx1 : r1 * r1 = r0 * r0 + 2 * ((ds / 2) / (1 / r0)) * dot3 r v +
      ((ds / 2) / (1 / r0)) * ((ds / 2) / (1 / r0)) * sqNorm3 v := by rw [← hx1_eq, sq_add_smul, hn0]
  have hv1_eq : sqNorm3 (sub3 v (smul3 (ds / (r1 * r1)) (add3 r (smul3 ((ds / 2) / (1 / r0)) v)))) =
      sqNorm3 v - 2 * (ds / (r1 * r1)) * (dot3 r v + ((ds / 2) / (1 / r0)) * sqNorm3 v) +
      (ds / (r1 * r1)) * (ds / (r1 * r1)) * (r1 * r1) := by
    rw [sq_sub_smul, (by simp only [dot3]; grind : dot3 v (add3 r (smul3 ((ds / 2) / (1 / r0)) v)) =
      dot3 (add3 r (smul3 ((ds / 2) / (1 / r0)) v)) v), dot_add_smul_r, hx1_eq]
  have hdx1v1 : dot3 (add3 r (smul3 ((ds / 2) / (1 / r0)) v))
      (sub3 v (smul3 (ds / (r1 * r1)) (add3 r (smul3 ((ds / 2) / (1 / r0)) v)))) =
      dot3 r v + ((ds / 2) / (1 / r0)) * sqNorm3 v - (ds / (r1 * r1)) * (r1 * r1) := by
    rw [dot_sub_smul_l, dot_add_smul_r, hx1_eq]
  have hst2 : (loghLeap r v ds B0 r1).2 =
      sub3 v (smul3 (ds / (r1 * r1)) (add3 r (smul3 ((ds / 2) / (1 / r0)) v))) := by
    simp only [loghLeap, hTB, hden1]
  have hx2_vec : sqNorm3 (loghLeap r v ds B0 r1).1 =
      r1 * r1 + 2 * ((ds / 2) / ((1 / 2 : K) * sqNorm3 (loghLeap r v ds B0 r1).2 + B0)) *
        (dot3 r v + ((ds / 2) / (1 / r0)) * sqNorm3 v - (ds / (r1 * r1)) * (r1 * r1)) +
      ((ds / 2) / ((1 / 2 : K) * sqNorm3 (loghLeap r v ds B0 r1).2 + B0)) *
      ((ds / 2) / ((1 / 2 : K) * sqNorm3 (loghLeap r v ds B0 r1).2 + B0)) *
        sqNorm3 (loghLeap r v ds B0 r1).2 := by
    unfold loghLeap; dsimp only; rw [hTB, hden1, sq_add_smul, hx1_eq, hdx1v1]
  rw [hst2, hv1_eq] at hTB1 hsame hx2_vec
  have hx2 : r2 * r2 = _ := hn2.symm.trans hx2_vec
  have hcore := logh_scalar_core h2 r0 r1 r2 ds B0 (dot3 r v) (sqNorm3 v) hr0 hr1 hr2 hB0 hx1 hTB1 hx2 hsame
  dsimp only; rw [hst2, hv1_eq]; exact hcore

def taoCouplingStep {K : Type u} [Lean.Grind.Field K]
    (q p x y : Vec3 K) (ct st : K) : Vec3 K × Vec3 K × Vec3 K × Vec3 K :=
  let dq := sub3 q x; let dp := sub3 p y
  (smul3 (1 / 2 : K) (add3 (add3 q x) (add3 (smul3 ct dq) (smul3 st dp))),
   smul3 (1 / 2 : K) (add3 (add3 p y) (sub3 (smul3 ct dp) (smul3 st dq))),
   smul3 (1 / 2 : K) (sub3 (add3 q x) (add3 (smul3 ct dq) (smul3 st dp))),
   smul3 (1 / 2 : K) (sub3 (add3 p y) (sub3 (smul3 ct dp) (smul3 st dq))))

theorem tao_coupling_preserves_divergence_and_diagonal {K : Type u} [Lean.Grind.Field K]
    (h2 : (2 : K) ≠ 0) (q p x y : Vec3 K) (ct st : K) (hcirc : ct * ct + st * st = 1) :
    let stp := taoCouplingStep q p x y ct st
    (sqNorm3 (sub3 stp.1 stp.2.2.1) + sqNorm3 (sub3 stp.2.1 stp.2.2.2) =
      sqNorm3 (sub3 q x) + sqNorm3 (sub3 p y)) ∧
    ((q = x ∧ p = y) → stp = (q, p, x, y)) := by
  refine ⟨by unfold taoCouplingStep; simp only [sqNorm3, dot3, add3, sub3, smul3]; grind, ?_⟩
  intro ⟨hqx, hpy⟩; subst hqx hpy; unfold taoCouplingStep
  refine Prod.ext (Vec3.ext ?_ ?_ ?_) (Prod.ext (Vec3.ext ?_ ?_ ?_) (Prod.ext (Vec3.ext ?_ ?_ ?_) (Vec3.ext ?_ ?_ ?_))) <;>
    simp only [add3, sub3, smul3] <;> grind

end TriBodyVol1
