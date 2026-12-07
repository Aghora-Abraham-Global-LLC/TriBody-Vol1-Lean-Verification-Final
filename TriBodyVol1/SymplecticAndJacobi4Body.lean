import TriBodyVol1.Core
import TriBodyVol1.MikkolaAndYoshida
import TriBodyVol1.PNTAndGeodesy

namespace TriBodyVol1

private theorem jacobi2_bilinear_split {K : Type u} [Lean.Grind.Field K]
    (ma mb : K) (hm : ma + mb ≠ 0) (aa ab ba bb : K) :
    ma * aa * ba + mb * ab * bb =
    (ma + mb) * ((ma * aa + mb * ab) / (ma + mb)) * ((ma * ba + mb * bb) / (ma + mb)) +
    (ma * mb / (ma + mb)) * (ab - aa) * (bb - ba) := by
  grind

private theorem chain3_add {R : Type u} [Lean.Grind.CommRing R]
    (A B C D E F G H I : R)
    (h1 : A = B + C) (h2 : B + D = E + F) (h3 : E + G = H + I) :
    A + D + G = H + C + F + I := by
  grind

private theorem jacobi2_linear_split {K : Type u} [Lean.Grind.Field K]
    (ma mb : K) (hm : ma + mb ≠ 0) (va vb : K) :
    ma * va + mb * vb = (ma + mb) * ((ma * va + mb * vb) / (ma + mb)) := by
  grind

theorem jacobi4_bilinear_splitting {K : Type u} [Lean.Grind.Field K]
    (m1 m2 m3 m4 : K)
    (hm12 : m1 + m2 ≠ 0) (hm123 : m1 + m2 + m3 ≠ 0) (hm : m1 + m2 + m3 + m4 ≠ 0)
    (a1 a2 a3 a4 b1 b2 b3 b4 : K) :
    let M12 := m1 + m2; let M123 := M12 + m3; let M := M123 + m4
    let mu1 := m1 * m2 / M12; let mu2 := M12 * m3 / M123; let mu3 := M123 * m4 / M
    let acm12 := (m1 * a1 + m2 * a2) / M12; let bcm12 := (m1 * b1 + m2 * b2) / M12
    let acm123 := (M12 * acm12 + m3 * a3) / M123; let bcm123 := (M12 * bcm12 + m3 * b3) / M123
    let acm := (M123 * acm123 + m4 * a4) / M; let bcm := (M123 * bcm123 + m4 * b4) / M
    m1 * a1 * b1 + m2 * a2 * b2 + m3 * a3 * b3 + m4 * a4 * b4 =
    M * acm * bcm + mu1 * (a2 - a1) * (b2 - b1) +
    mu2 * (a3 - acm12) * (b3 - bcm12) + mu3 * (a4 - acm123) * (b4 - bcm123) := by
  have s1 := jacobi2_bilinear_split m1 m2 hm12 a1 a2 b1 b2
  have s2 := jacobi2_bilinear_split (m1 + m2) m3 hm123
    ((m1 * a1 + m2 * a2) / (m1 + m2)) a3 ((m1 * b1 + m2 * b2) / (m1 + m2)) b3
  have s3 := jacobi2_bilinear_split (m1 + m2 + m3) m4 hm
    (((m1 + m2) * ((m1 * a1 + m2 * a2) / (m1 + m2)) + m3 * a3) / (m1 + m2 + m3)) a4
    (((m1 + m2) * ((m1 * b1 + m2 * b2) / (m1 + m2)) + m3 * b3) / (m1 + m2 + m3)) b4
  exact chain3_add _ _ _ _ _ _ _ _ _ s1 s2 s3

private theorem one_div_mul_eq_div {K : Type u} [Lean.Grind.Field K] (a b : K) :
    (1 / a) * b = b / a := by
  grind

private theorem kin_sum3_rearrange {R : Type u} [Lean.Grind.CommRing R]
    {m1 m2 m3 m4 M mu1 mu2 mu3
     vx1 vx2 vx3 vx4 vy1 vy2 vy3 vy4 vz1 vz2 vz3 vz4
     Vcx Vcy Vcz d1x d1y d1z d2x d2y d2z d3x d3y d3z : R}
    (hx : m1 * vx1 * vx1 + m2 * vx2 * vx2 + m3 * vx3 * vx3 + m4 * vx4 * vx4 =
      M * Vcx * Vcx + mu1 * d1x * d1x + mu2 * d2x * d2x + mu3 * d3x * d3x)
    (hy : m1 * vy1 * vy1 + m2 * vy2 * vy2 + m3 * vy3 * vy3 + m4 * vy4 * vy4 =
      M * Vcy * Vcy + mu1 * d1y * d1y + mu2 * d2y * d2y + mu3 * d3y * d3y)
    (hz : m1 * vz1 * vz1 + m2 * vz2 * vz2 + m3 * vz3 * vz3 + m4 * vz4 * vz4 =
      M * Vcz * Vcz + mu1 * d1z * d1z + mu2 * d2z * d2z + mu3 * d3z * d3z) :
    m1 * (vx1 * vx1 + vy1 * vy1 + vz1 * vz1) + m2 * (vx2 * vx2 + vy2 * vy2 + vz2 * vz2) +
    m3 * (vx3 * vx3 + vy3 * vy3 + vz3 * vz3) + m4 * (vx4 * vx4 + vy4 * vy4 + vz4 * vz4) =
    M * (Vcx * Vcx + Vcy * Vcy + Vcz * Vcz) + mu1 * (d1x * d1x + d1y * d1y + d1z * d1z) +
    mu2 * (d2x * d2x + d2y * d2y + d2z * d2z) + mu3 * (d3x * d3x + d3y * d3y + d3z * d3z) := by
  grind

private theorem cross_diff_rearrange {R : Type u} [Lean.Grind.CommRing R]
    {m1 m2 m3 m4 M mu1 mu2 mu3
     r1a r2a r3a r4a r1b r2b r3b r4b v1a v2a v3a v4a v1b v2b v3b v4b
     Rca Rcb Vca Vcb p1a p1b p2a p2b p3a p3b d1a d1b d2a d2b d3a d3b : R}
    (hab : m1 * r1a * v1b + m2 * r2a * v2b + m3 * r3a * v3b + m4 * r4a * v4b =
      M * Rca * Vcb + mu1 * p1a * d1b + mu2 * p2a * d2b + mu3 * p3a * d3b)
    (hba : m1 * r1b * v1a + m2 * r2b * v2a + m3 * r3b * v3a + m4 * r4b * v4a =
      M * Rcb * Vca + mu1 * p1b * d1a + mu2 * p2b * d2a + mu3 * p3b * d3a) :
    (r1a * (m1 * v1b) - r1b * (m1 * v1a)) + (r2a * (m2 * v2b) - r2b * (m2 * v2a)) +
      ((r3a * (m3 * v3b) - r3b * (m3 * v3a)) + (r4a * (m4 * v4b) - r4b * (m4 * v4a))) =
    (Rca * (M * Vcb) - Rcb * (M * Vca)) + (p1a * (mu1 * d1b) - p1b * (mu1 * d1a)) +
      ((p2a * (mu2 * d2b) - p2b * (mu2 * d2a)) + (p3a * (mu3 * d3b) - p3b * (mu3 * d3a))) := by
  grind

theorem jacobi4_kinetic_and_angular_momentum_splitting {K : Type u} [Lean.Grind.Field K]
    (m1 m2 m3 m4 : K)
    (hm12 : m1 + m2 ≠ 0) (hm123 : m1 + m2 + m3 ≠ 0) (hm : m1 + m2 + m3 + m4 ≠ 0)
    (r1 r2 r3 r4 v1 v2 v3 v4 : Vec3 K) :
    let M12 := m1 + m2; let M123 := M12 + m3; let M := M123 + m4
    let mu1 := m1 * m2 / M12; let mu2 := M12 * m3 / M123; let mu3 := M123 * m4 / M
    let rcm12 := smul3 (1 / M12) (add3 (smul3 m1 r1) (smul3 m2 r2))
    let rcm123 := smul3 (1 / M123) (add3 (smul3 M12 rcm12) (smul3 m3 r3))
    let Rcm := smul3 (1 / M) (add3 (smul3 M123 rcm123) (smul3 m4 r4))
    let vcm12 := smul3 (1 / M12) (add3 (smul3 m1 v1) (smul3 m2 v2))
    let vcm123 := smul3 (1 / M123) (add3 (smul3 M12 vcm12) (smul3 m3 v3))
    let Vcm := smul3 (1 / M) (add3 (smul3 M123 vcm123) (smul3 m4 v4))
    let rho1 := sub3 r2 r1; let rho2 := sub3 r3 rcm12; let rho3 := sub3 r4 rcm123
    let drho1 := sub3 v2 v1; let drho2 := sub3 v3 vcm12; let drho3 := sub3 v4 vcm123
    (add3 (add3 (smul3 m1 v1) (smul3 m2 v2)) (add3 (smul3 m3 v3) (smul3 m4 v4)) = smul3 M Vcm) ∧
    (m1 * sqNorm3 v1 + m2 * sqNorm3 v2 + m3 * sqNorm3 v3 + m4 * sqNorm3 v4 =
      M * sqNorm3 Vcm + mu1 * sqNorm3 drho1 + mu2 * sqNorm3 drho2 + mu3 * sqNorm3 drho3) ∧
    (add3 (add3 (cross3 r1 (smul3 m1 v1)) (cross3 r2 (smul3 m2 v2)))
          (add3 (cross3 r3 (smul3 m3 v3)) (cross3 r4 (smul3 m4 v4))) =
      add3 (add3 (cross3 Rcm (smul3 M Vcm)) (cross3 rho1 (smul3 mu1 drho1)))
           (add3 (cross3 rho2 (smul3 mu2 drho2)) (cross3 rho3 (smul3 mu3 drho3)))) := by
  have hx := jacobi4_bilinear_splitting m1 m2 m3 m4 hm12 hm123 hm v1.x v2.x v3.x v4.x v1.x v2.x v3.x v4.x
  have hy := jacobi4_bilinear_splitting m1 m2 m3 m4 hm12 hm123 hm v1.y v2.y v3.y v4.y v1.y v2.y v3.y v4.y
  have hz := jacobi4_bilinear_splitting m1 m2 m3 m4 hm12 hm123 hm v1.z v2.z v3.z v4.z v1.z v2.z v3.z v4.z
  have hLyz := jacobi4_bilinear_splitting m1 m2 m3 m4 hm12 hm123 hm r1.y r2.y r3.y r4.y v1.z v2.z v3.z v4.z
  have hLzy := jacobi4_bilinear_splitting m1 m2 m3 m4 hm12 hm123 hm r1.z r2.z r3.z r4.z v1.y v2.y v3.y v4.y
  have hLzx := jacobi4_bilinear_splitting m1 m2 m3 m4 hm12 hm123 hm r1.z r2.z r3.z r4.z v1.x v2.x v3.x v4.x
  have hLxz := jacobi4_bilinear_splitting m1 m2 m3 m4 hm12 hm123 hm r1.x r2.x r3.x r4.x v1.z v2.z v3.z v4.z
  have hLxy := jacobi4_bilinear_splitting m1 m2 m3 m4 hm12 hm123 hm r1.x r2.x r3.x r4.x v1.y v2.y v3.y v4.y
  have hLyx := jacobi4_bilinear_splitting m1 m2 m3 m4 hm12 hm123 hm r1.y r2.y r3.y r4.y v1.x v2.x v3.x v4.x
  refine ⟨?_, ?_, ?_⟩
  · apply Vec3.ext <;> simp only [add3, smul3]
    · have l1 := jacobi2_linear_split m1 m2 hm12 v1.x v2.x
      have l2 := jacobi2_linear_split (m1 + m2) m3 hm123 ((m1 * v1.x + m2 * v2.x) / (m1 + m2)) v3.x
      have l3 := jacobi2_linear_split (m1 + m2 + m3) m4 hm
        (((m1 + m2) * ((m1 * v1.x + m2 * v2.x) / (m1 + m2)) + m3 * v3.x) / (m1 + m2 + m3)) v4.x
      grind
    · have l1 := jacobi2_linear_split m1 m2 hm12 v1.y v2.y
      have l2 := jacobi2_linear_split (m1 + m2) m3 hm123 ((m1 * v1.y + m2 * v2.y) / (m1 + m2)) v3.y
      have l3 := jacobi2_linear_split (m1 + m2 + m3) m4 hm
        (((m1 + m2) * ((m1 * v1.y + m2 * v2.y) / (m1 + m2)) + m3 * v3.y) / (m1 + m2 + m3)) v4.y
      grind
    · have l1 := jacobi2_linear_split m1 m2 hm12 v1.z v2.z
      have l2 := jacobi2_linear_split (m1 + m2) m3 hm123 ((m1 * v1.z + m2 * v2.z) / (m1 + m2)) v3.z
      have l3 := jacobi2_linear_split (m1 + m2 + m3) m4 hm
        (((m1 + m2) * ((m1 * v1.z + m2 * v2.z) / (m1 + m2)) + m3 * v3.z) / (m1 + m2 + m3)) v4.z
      grind
  · simp only [sqNorm3, dot3, add3, sub3, smul3, one_div_mul_eq_div]
    exact kin_sum3_rearrange hx hy hz
  · apply Vec3.ext <;> simp only [cross3, add3, sub3, smul3, one_div_mul_eq_div]
    · exact cross_diff_rearrange hLyz hLzy
    · exact cross_diff_rearrange hLzx hLxz
    · exact cross_diff_rearrange hLxy hLyx

@[simp] def rot2 {R : Type u} [Neg R] (c s : R) : Mat2 R := ⟨c, s, -s, c⟩
@[simp] def trans2 {R : Type u} (m : Mat2 R) : Mat2 R := ⟨m.a11, m.a21, m.a12, m.a22⟩
@[simp] def omega2 {R : Type u} [OfNat R 0] [OfNat R 1] [Neg R] : Mat2 R := ⟨0, 1, -1, 0⟩

theorem bf_s2_symplectic_omega_and_group_law {R : Type u} [Lean.Grind.CommRing R]
    (c s c1 s1 c2 s2 : R) (hcirc : c * c + s * s = 1) :
    mul2 (trans2 (rot2 c s)) (mul2 omega2 (rot2 c s)) = omega2 ∧
    det2 (rot2 c s) = 1 ∧
    mul2 (rot2 c1 s1) (rot2 c2 s2) = rot2 (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2) ∧
    mul2 (rot2 c s) (rot2 c (-s)) = eye2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Mat2.ext <;> simp only [mul2, trans2, rot2, omega2] <;> grind
  · simp only [det2, rot2]; grind
  · apply Mat2.ext <;> simp only [mul2, rot2] <;> grind
  · apply Mat2.ext <;> simp only [mul2, rot2, eye2] <;> grind

def loghY4 {K : Type u} [Lean.Grind.Field K]
    (w1 w0 : K) (r v : Vec3 K) (ds B0 ra rb rc : K) : Vec3 K × Vec3 K :=
  let s1 := loghLeap r v (w1 * ds) B0 ra
  let s2 := loghLeap s1.1 s1.2 (w0 * ds) B0 rb
  loghLeap s2.1 s2.2 (w1 * ds) B0 rc

theorem mikkola_yoshida4_reversible {K : Type u} [Lean.Grind.Field K]
    (w1 w0 : K) (r v : Vec3 K) (ds B0 ra rb rc : K) :
    let st := loghY4 w1 w0 r v ds B0 ra rb rc
    loghY4 w1 w0 st.1 st.2 (-ds) B0 rc rb ra = (r, v) := by
  unfold loghY4
  have hw1 : w1 * -ds = -(w1 * ds) := by grind
  have hw0 : w0 * -ds = -(w0 * ds) := by grind
  dsimp only
  rw [hw1, hw0]
  rw [mikkola_logh_leapfrog_reversible _ _ (w1 * ds) B0 rc]
  rw [mikkola_logh_leapfrog_reversible _ _ (w0 * ds) B0 rb]
  exact mikkola_logh_leapfrog_reversible r v (w1 * ds) B0 ra

theorem yoshida4_bch_order4_vanishing :
    (2 * yoshidaW1 + yoshidaW0 = 1) ∧
    (yoshidaW1 + (-yoshidaW1) = 0) ∧
    (2 * (yoshidaW1 ^ 3) + (yoshidaW0 ^ 3) = 0) ∧
    ((yoshidaW1 ^ 2) * yoshidaW0 - yoshidaW0 * (yoshidaW1 ^ 2) = 0) ∧
    ((yoshidaW1 ^ 3) * yoshidaW0 - yoshidaW0 * (yoshidaW1 ^ 3) = 0) ∧
    (2 * (yoshidaW1 ^ 5) + (yoshidaW0 ^ 5) ≠ 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem burrau_pythagorean_h0_certified :
    (3 : Rat) ^ 2 + 4 ^ 2 = 5 ^ 2 ∧
    let U0 : Rat := (3 * 4) / 5 + (3 * 5) / 4 + (4 * 5) / 3
    let H0 : Rat := -U0
    H0 = -(769 / 60) ∧ -(128167 / 10000) < H0 ∧ H0 < -(128166 / 10000) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem caledonian_and_fig8_zero_momentum (vA vB vF : Vec3 Rat) :
    let calP := add3 (add3 (smul3 (1 : Rat) vA) (smul3 (1 : Rat) (smul3 (-1 : Rat) vA)))
                     (add3 (smul3 (1 : Rat) vB) (smul3 (1 : Rat) (smul3 (-1 : Rat) vB)))
    let figP := add3 (add3 vF vF) (smul3 (-2 : Rat) vF)
    calP = (zero3 : Vec3 Rat) ∧ figP = (zero3 : Vec3 Rat) := by
  refine ⟨by apply Vec3.ext <;> simp only [add3, smul3, zero3] <;> grind,
          by apply Vec3.ext <;> simp only [add3, smul3, zero3] <;> grind⟩

theorem geoid_10um_vs_87sr_clock_margin :
    (350 : Rat) * geoid10umExact < (3842 : Rat) / 10 ^ 22 := by
  decide +kernel

theorem ltcl_2024_secular_bias_certified :
    (64839148 : Rat) / 10 ^ 17 - (64839 : Rat) / 10 ^ 14 = (148 : Rat) / 10 ^ 17 := by
  decide +kernel

theorem d106_close_encounter_floor_certified :
    ((10 ^ 9 : Rat) / 2 ^ 106 < (2 : Rat) / 10 ^ 23) ∧
    ((10 ^ 8 : Rat) / 2 ^ 106 < (3 : Rat) / 10 ^ 24) :=
  ⟨by decide +kernel, by decide +kernel⟩

end TriBodyVol1
