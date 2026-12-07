import TriBodyVol1.Core

namespace TriBodyVol1

def svStep {K : Type u} [Lean.Grind.Field K] (h : K) : Mat2 K :=
  ⟨1 - (h * h) / 2, h, -h + (h * h * h) / 4, 1 - (h * h) / 2⟩

def svIterate {K : Type u} [Lean.Grind.Field K] (h : K) : Nat → Mat2 K
  | 0 => eye2
  | n + 1 => mul2 (svStep h) (svIterate h n)

theorem sv_step_det_one {K : Type u} [Lean.Grind.Field K] (h2 : (2 : K) ≠ 0) (h : K) :
    det2 (svStep h) = 1 := by
  unfold det2 svStep; grind

theorem mat2_det_mul {R : Type u} [Lean.Grind.CommRing R] (A B : Mat2 R) :
    det2 (mul2 A B) = det2 A * det2 B := by
  unfold det2 mul2; grind

theorem stormer_verlet_all_steps_det_one {K : Type u} [Lean.Grind.Field K]
    (h2 : (2 : K) ≠ 0) (h : K) : ∀ n : Nat, det2 (svIterate h n) = 1 := by
  intro n
  induction n with
  | zero => unfold svIterate eye2 det2; grind
  | succ k ih => unfold svIterate; rw [mat2_det_mul, sv_step_det_one h2 h, ih]; grind

theorem battin_encke_algebraic_identity {K : Type u} [Lean.Grind.Field K]
    (q r32 : K) (hr : r32 * r32 = (1 + q) * (1 + q) * (1 + q)) (hden : 1 + r32 ≠ 0) :
    q * (3 + 3 * q + q * q) / (1 + r32) = r32 - 1 := by
  grind

theorem geoid_10um_factored_equivalence {K : Type u} [Lean.Grind.Field K]
    (mu_e R_e dh c : K) (hR : R_e ≠ 0) (hRdh : R_e + dh ≠ 0) (hc : c ≠ 0) :
    (mu_e / R_e - mu_e / (R_e + dh)) / (c * c) =
    (mu_e * dh) / (R_e * (R_e + dh) * c * c) := by
  grind

def geoid10umExact : Rat :=
  ((398600441800000 : Rat) * ((1 : Rat) / 100000)) /
  ((6378137 : Rat) * ((6378137 : Rat) + (1 : Rat) / 100000) * (299792458 : Rat) * (299792458 : Rat))

theorem geoid_10um_certified_floor :
    (10902062 : Rat) / 10 ^ 28 < geoid10umExact ∧ geoid10umExact < (10902064 : Rat) / 10 ^ 28 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem mbf14_pairwise_triangular_closure {K : Type u} [Lean.Grind.Field K]
    (r1 r2 r3 : Vec3 K) (d12 d23 d13 : K)
    (hd12 : d12 ≠ 0) (hd23 : d23 ≠ 0) (hd13 : d13 ≠ 0)
    (hn12 : sqNorm3 (sub3 r2 r1) = d12 * d12)
    (hn23 : sqNorm3 (sub3 r3 r2) = d23 * d23)
    (hn13 : sqNorm3 (sub3 r3 r1) = d13 * d13) :
    let u12 := 1 / d12; let u23 := 1 / d23; let u13 := 1 / d13
    let q12 := smul3 u12 (sub3 r2 r1)
    let q23 := smul3 u23 (sub3 r3 r2)
    let q13 := smul3 u13 (sub3 r3 r1)
    sqNorm3 q12 = 1 ∧ sqNorm3 q23 = 1 ∧ sqNorm3 q13 = 1 ∧
    sub3 (add3 (smul3 (1 / u12) q12) (smul3 (1 / u23) q23)) (smul3 (1 / u13) q13) =
      (zero3 : Vec3 K) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sqNorm3 dot3 smul3 sub3; unfold sqNorm3 dot3 sub3 at hn12; grind
  · unfold sqNorm3 dot3 smul3 sub3; unfold sqNorm3 dot3 sub3 at hn23; grind
  · unfold sqNorm3 dot3 smul3 sub3; unfold sqNorm3 dot3 sub3 at hn13; grind
  · apply Vec3.ext <;> unfold sub3 add3 smul3 zero3 <;> grind

/-- Official TriBodyVol1 Contract #5: Sp(2,R) + Battin-Encke + 10um Geoid + M_BF^14 closure. -/
theorem battin_encke_and_triangular_closure_exact {K : Type u} [Lean.Grind.Field K]
    (h2 : (2 : K) ≠ 0) (h : K) (q r32 : K)
    (hr : r32 * r32 = (1 + q) * (1 + q) * (1 + q)) (hden : 1 + r32 ≠ 0)
    (mu_e R_e dh c : K) (hR : R_e ≠ 0) (hRdh : R_e + dh ≠ 0) (hc : c ≠ 0)
    (r1 r2 r3 : Vec3 K) (d12 d23 d13 : K)
    (hd12 : d12 ≠ 0) (hd23 : d23 ≠ 0) (hd13 : d13 ≠ 0)
    (hn12 : sqNorm3 (sub3 r2 r1) = d12 * d12)
    (hn23 : sqNorm3 (sub3 r3 r2) = d23 * d23)
    (hn13 : sqNorm3 (sub3 r3 r1) = d13 * d13) :
    (∀ n : Nat, det2 (svIterate h n) = 1) ∧
    (q * (3 + 3 * q + q * q) / (1 + r32) = r32 - 1) ∧
    ((mu_e / R_e - mu_e / (R_e + dh)) / (c * c) =
      (mu_e * dh) / (R_e * (R_e + dh) * c * c)) ∧
    (let u12 := 1 / d12; let u23 := 1 / d23; let u13 := 1 / d13
     let q12 := smul3 u12 (sub3 r2 r1)
     let q23 := smul3 u23 (sub3 r3 r2)
     let q13 := smul3 u13 (sub3 r3 r1)
     sub3 (add3 (smul3 (1 / u12) q12) (smul3 (1 / u23) q23)) (smul3 (1 / u13) q13) =
       (zero3 : Vec3 K) ∧
     sqNorm3 q12 = 1 ∧ sqNorm3 q23 = 1 ∧ sqNorm3 q13 = 1) := by
  have htri := mbf14_pairwise_triangular_closure r1 r2 r3 d12 d23 d13 hd12 hd23 hd13 hn12 hn23 hn13
  exact ⟨stormer_verlet_all_steps_det_one h2 h, battin_encke_algebraic_identity q r32 hr hden,
         geoid_10um_factored_equivalence mu_e R_e dh c hR hRdh hc,
         htri.2.2.2, htri.1, htri.2.1, htri.2.2.1⟩

end TriBodyVol1
