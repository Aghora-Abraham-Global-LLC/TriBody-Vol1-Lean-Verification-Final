import TriBodyVol1.Core

namespace TriBodyVol1

@[simp] def ksApply {R : Type u} [Add R] [Sub R] [Mul R] [OfNat R 2] (u : Vec4 R) : Vec3 R :=
  ⟨u.u1 * u.u1 - u.u2 * u.u2 - u.u3 * u.u3 + u.u4 * u.u4,
   2 * (u.u1 * u.u2 - u.u3 * u.u4), 2 * (u.u1 * u.u3 + u.u2 * u.u4)⟩

@[simp] def ksMatVec {R : Type u} [Add R] [Sub R] [Mul R] (u a : Vec4 R) : Vec3 R :=
  ⟨u.u1 * a.u1 - u.u2 * a.u2 - u.u3 * a.u3 + u.u4 * a.u4,
   u.u2 * a.u1 + u.u1 * a.u2 - u.u4 * a.u3 - u.u3 * a.u4,
   u.u3 * a.u1 + u.u4 * a.u2 + u.u1 * a.u3 + u.u2 * a.u4⟩

@[simp] def ksTransposeVec {R : Type u} [Add R] [Sub R] [Neg R] [Mul R]
    (u : Vec4 R) (v : Vec3 R) : Vec4 R :=
  ⟨u.u1 * v.x + u.u2 * v.y + u.u3 * v.z, -u.u2 * v.x + u.u1 * v.y + u.u4 * v.z,
   -u.u3 * v.x - u.u4 * v.y + u.u1 * v.z, u.u4 * v.x - u.u3 * v.y + u.u2 * v.z⟩

@[simp] def ksPrime {K : Type u} [Lean.Grind.Field K] (u : Vec4 K) (v : Vec3 K) : Vec4 K :=
  smul4 (1 / 2 : K) (ksTransposeVec u v)

@[simp] def ksSkewMul {R : Type u} [Neg R] (b : Vec4 R) : Vec4 R := ⟨-b.u4, b.u3, -b.u2, b.u1⟩

theorem ks_hopf_norm_identity {R : Type u} [Lean.Grind.CommRing R] (u : Vec4 R) :
    sqNorm3 (ksApply u) = (sqNorm4 u) * (sqNorm4 u) ∧ ksMatVec u u = ksApply u := by
  refine ⟨by simp only [sqNorm3, dot3, ksApply, sqNorm4, dot4]; grind,
          by apply Vec3.ext <;> simp only [ksMatVec, ksApply] <;> grind⟩

theorem ks_matrix_orthogonality {R : Type u} [Lean.Grind.CommRing R] (u : Vec4 R) (v : Vec3 R) :
    ksMatVec u (ksTransposeVec u v) = smul3 (sqNorm4 u) v := by
  apply Vec3.ext <;> simp only [ksMatVec, ksTransposeVec, smul3, sqNorm4, dot4] <;> grind

theorem ks_bilinear_skew_matrix_form {R : Type u} [Lean.Grind.CommRing R] (a b : Vec4 R) :
    jb4 a b = dot4 a (ksSkewMul b) ∧ jb4 a b = -jb4 b a ∧ jb4 a a = 0 := by
  simp only [jb4, dot4, ksSkewMul]; refine ⟨by grind, by grind, by grind⟩

theorem ks_harmonic_jb_invariant_general {K : Type u} [Lean.Grind.Field K]
    (u0 up0 : Vec4 K) (ct st ω : K) (hω : ω ≠ 0) (hcirc : ct * ct + st * st = 1) :
    let u_tau := add4 (smul4 ct u0) (smul4 (st / ω) up0)
    let up_tau := sub4 (smul4 ct up0) (smul4 (ω * st) u0)
    jb4 u_tau up_tau = jb4 u0 up0 := by
  simp only [jb4, add4, sub4, smul4]; grind

theorem ks_bilinear_involution_zero {K : Type u} [Lean.Grind.Field K]
    (_h2 : (2 : K) ≠ 0) (u : Vec4 K) (v : Vec3 K)
    (ct st ω : K) (hω : ω ≠ 0) (hcirc : ct * ct + st * st = 1) :
    let up0 := ksPrime u v
    let u_tau := add4 (smul4 ct u) (smul4 (st / ω) up0)
    let up_tau := sub4 (smul4 ct up0) (smul4 (ω * st) u)
    jb4 u up0 = 0 ∧ jb4 u_tau up_tau = 0 ∧
    (ksMatVec u up0 = smul3 ((1 / 2 : K) * sqNorm4 u) v) := by
  have hjb0 : jb4 u (ksPrime u v) = 0 := by simp only [jb4, ksPrime, smul4, ksTransposeVec]; grind
  have hinv := ks_harmonic_jb_invariant_general u (ksPrime u v) ct st ω hω hcirc
  refine ⟨hjb0, ?_, ?_⟩
  · rw [hinv, hjb0]
  · apply Vec3.ext <;> simp only [ksMatVec, ksPrime, smul4, ksTransposeVec, smul3, sqNorm4, dot4] <;> grind

theorem ks_piecewise_lift_right_inverse {K : Type u} [Lean.Grind.Field K]
    (h2 : (2 : K) ≠ 0) (pos : Vec3 K) (r u1 u2 : K) (hr : sqNorm3 pos = r * r) :
    (u1 ≠ 0 → 2 * u1 * u1 = r + pos.x →
      let u := (⟨u1, pos.y / (2 * u1), pos.z / (2 * u1), 0⟩ : Vec4 K)
      ksApply u = pos ∧ sqNorm4 u = r) ∧
    (u2 ≠ 0 → 2 * u2 * u2 = r - pos.x →
      let u := (⟨pos.y / (2 * u2), u2, 0, pos.z / (2 * u2)⟩ : Vec4 K)
      ksApply u = pos ∧ sqNorm4 u = r) := by
  refine ⟨?_, ?_⟩
  · intro hu1 hx
    have h2u1 : 2 * u1 ≠ 0 := field_mul_ne_zero h2 hu1
    refine ⟨by apply Vec3.ext <;> simp only [ksApply] <;> simp only [sqNorm3, dot3] at hr <;> grind,
            by simp only [sqNorm4, dot4]; simp only [sqNorm3, dot3] at hr; grind⟩
  · intro hu2 hx
    have h2u2 : 2 * u2 ≠ 0 := field_mul_ne_zero h2 hu2
    refine ⟨by apply Vec3.ext <;> simp only [ksApply] <;> simp only [sqNorm3, dot3] at hr <;> grind,
            by simp only [sqNorm4, dot4]; simp only [sqNorm3, dot3] at hr; grind⟩

end TriBodyVol1
