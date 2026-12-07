import TriBodyVol1.Core

namespace TriBodyVol1

theorem mbf20_dirac_lift_ring {R : Type u} [Lean.Grind.CommRing R]
    (q P : Vec3 R) (r : R) :
    let p_q_unit := sub3 P (smul3 (dot3 q P) q)
    let p_q := smul3 r p_q_unit
    let rho := smul3 r q
    dot3 q p_q = r * (dot3 q P) * (1 - sqNorm3 q) ∧
    (sqNorm3 q = 1 →
      dot3 q p_q = 0 ∧ cross3 q (cross3 P q) = p_q_unit ∧ sqNorm3 p_q = sqNorm3 (cross3 rho P)) := by
  refine ⟨?_, ?_⟩
  · simp only [dot3, smul3, sub3, sqNorm3]; grind
  · intro hq; simp only [sqNorm3, dot3] at hq
    refine ⟨?_, ?_, ?_⟩
    · simp only [dot3, smul3, sub3]; grind
    · apply Vec3.ext <;> simp only [cross3, sub3, smul3, dot3] <;> grind
    · simp only [sqNorm3, dot3, cross3, smul3, sub3]; grind

theorem mbf20_dirac_lift_field {K : Type u} [Lean.Grind.Field K]
    (rho rhodot : Vec3 K) (r mu Lc : K) (hr : r ≠ 0) (hmu : mu ≠ 0) (hlc : Lc ≠ 0)
    (hnorm : sqNorm3 rho = r * r) :
    let u := Lc / r; let q := smul3 (1 / r) rho; let P := smul3 mu rhodot
    let p_u := -(r * r / Lc) * dot3 q P; let p_q := smul3 (Lc / u) (cross3 q (cross3 P q))
    let rho_rec := smul3 (Lc / u) q
    let rhodot_rec := add3 (smul3 (-(u * u / (mu * Lc)) * p_u) q) (smul3 (u / (mu * Lc)) p_q)
    sqNorm3 q = 1 ∧ dot3 q p_q = 0 ∧ sqNorm3 p_q = sqNorm3 (cross3 rho P) ∧
    rho_rec = rho ∧ rhodot_rec = rhodot := by
  have hu_nz : Lc / r ≠ 0 := by
    intro hz
    have : (Lc / r) * (r / Lc) = 1 := by grind
    rw [hz] at this
    grind
  have hmulc : mu * Lc ≠ 0 := field_mul_ne_zero hmu hlc
  simp only [sqNorm3, dot3] at hnorm
  refine ⟨by simp only [sqNorm3, dot3, smul3]; grind,
          by simp only [dot3, smul3, cross3]; grind,
          by simp only [sqNorm3, dot3, cross3, smul3]; grind,
          by apply Vec3.ext <;> simp only [smul3] <;> grind,
          by apply Vec3.ext <;> simp only [add3, smul3, dot3, cross3] <;> grind⟩

theorem dirac_second_class_poisson_bracket {R : Type u} [Lean.Grind.CommRing R] (q p : Vec3 R) :
    dot3 (smul3 2 q) q - dot3 (zero3 : Vec3 R) p = 2 * sqNorm3 q := by
  simp only [dot3, smul3, zero3, sqNorm3]; grind

theorem dirac_sphere_orthogonal_preservation {R : Type u} [Lean.Grind.CommRing R]
    (u0 up0 : Vec3 R) (c s : R)
    (hu0 : sqNorm3 u0 = 1) (hup0 : sqNorm3 up0 = 1) (horth : dot3 u0 up0 = 0)
    (hcirc : c * c + s * s = 1) :
    let u_s := add3 (smul3 c u0) (smul3 s up0)
    let up_s := sub3 (smul3 c up0) (smul3 s u0)
    sqNorm3 u_s = 1 ∧ sqNorm3 up_s = 1 ∧ dot3 u_s up_s = 0 := by
  simp only [sqNorm3, dot3, add3, sub3, smul3] at hu0 hup0 horth ⊢
  refine ⟨by grind, by grind, by grind⟩

theorem bf_s2_init_orthonormal {K : Type u} [Lean.Grind.Field K]
    (r_vec v_vec : Vec3 K) (r c0 : K) (hr : r ≠ 0) (hc0 : c0 ≠ 0)
    (hrr : sqNorm3 r_vec = r * r) (hcc : sqNorm3 (cross3 r_vec v_vec) = c0 * c0) :
    let u0 := smul3 (1 / r) r_vec
    let up0 := smul3 (r / c0) (sub3 v_vec (smul3 (dot3 u0 v_vec) u0))
    sqNorm3 u0 = 1 ∧ sqNorm3 up0 = 1 ∧ dot3 u0 up0 = 0 := by
  simp only [sqNorm3, dot3, cross3] at hrr hcc
  refine ⟨by simp only [sqNorm3, dot3, smul3]; grind,
          by simp only [sqNorm3, dot3, smul3, sub3]; grind,
          by simp only [dot3, smul3, sub3]; grind⟩

theorem burdet_ferrandiz_exact_harmonic_energy {K : Type u} [Lean.Grind.Field K]
    (h2 : (2 : K) ≠ 0) (r_vec v_vec : Vec3 K) (r c0 mu ct st : K)
    (hr : r ≠ 0) (hc0 : c0 ≠ 0)
    (hrr : sqNorm3 r_vec = r * r) (hcc : sqNorm3 (cross3 r_vec v_vec) = c0 * c0)
    (hcirc : ct * ct + st * st = 1) :
    let u := smul3 (1 / r) r_vec; let rho := 1 / r; let rhop := -(dot3 u v_vec) / c0
    let shift0 := rho - mu / (c0 * c0)
    let rho_s := mu / (c0 * c0) + ct * shift0 + st * rhop
    let rhop_s := -st * shift0 + ct * rhop
    let H_phys := (1 / 2 : K) * sqNorm3 v_vec - mu / r
    let H_osc (rv rpv : K) :=
      (c0 * c0 / 2) * ((rv - mu / (c0 * c0)) * (rv - mu / (c0 * c0)) + rpv * rpv) -
      mu * mu / (2 * c0 * c0)
    H_phys = H_osc rho rhop ∧ H_osc rho_s rhop_s = H_osc rho rhop := by
  have hr2 : r * r ≠ 0 := field_mul_ne_zero hr hr
  have hc02 : c0 * c0 ≠ 0 := field_mul_ne_zero hc0 hc0
  have h2c02 : 2 * c0 * c0 ≠ 0 := field_mul_ne_zero (field_mul_ne_zero h2 hc0) hc0
  have hlagrange : sqNorm3 r_vec * sqNorm3 v_vec =
      (dot3 r_vec v_vec) * (dot3 r_vec v_vec) + sqNorm3 (cross3 r_vec v_vec) := by
    simp only [sqNorm3, dot3, cross3]; grind
  rw [hrr, hcc] at hlagrange
  refine ⟨?_, ?_⟩
  · dsimp only; simp only [sqNorm3, dot3, smul3] at hlagrange hrr ⊢; grind
  · dsimp only; grind

def gl3c1 : QSqrt15 := ⟨1 / 2, -(1 / 10)⟩
def gl3c2 : QSqrt15 := ⟨1 / 2, 0⟩
def gl3c3 : QSqrt15 := ⟨1 / 2, 1 / 10⟩

def gl3Quad (f : QSqrt15 → QSqrt15) : QSqrt15 :=
  QSqrt15.ofRat (5 / 18) * f gl3c1 + QSqrt15.ofRat (4 / 9) * f gl3c2 + QSqrt15.ofRat (5 / 18) * f gl3c3

private theorem q15_add (a b : QSqrt15) : a + b = QSqrt15.add a b := rfl
private theorem q15_mul (a b : QSqrt15) : a * b = QSqrt15.mul a b := rfl

private theorem gl3_add (f g : QSqrt15 → QSqrt15) :
    gl3Quad (fun x => f x + g x) = gl3Quad f + gl3Quad g := by
  apply QSqrt15.ext <;> simp only [gl3Quad, q15_add, q15_mul, QSqrt15.ofRat, QSqrt15.add, QSqrt15.mul] <;> grind

private theorem gl3_smul (c : Rat) (f : QSqrt15 → QSqrt15) :
    gl3Quad (fun x => QSqrt15.ofRat c * f x) = QSqrt15.ofRat c * gl3Quad f := by
  apply QSqrt15.ext <;> simp only [gl3Quad, q15_add, q15_mul, QSqrt15.ofRat, QSqrt15.add, QSqrt15.mul] <;> grind

private theorem gl3_m0 : gl3Quad (fun x => x ^ 0) = QSqrt15.ofRat 1 := by decide +kernel
private theorem gl3_m1 : gl3Quad (fun x => x ^ 1) = QSqrt15.ofRat (1 / 2) := by decide +kernel
private theorem gl3_m2 : gl3Quad (fun x => x ^ 2) = QSqrt15.ofRat (1 / 3) := by decide +kernel
private theorem gl3_m3 : gl3Quad (fun x => x ^ 3) = QSqrt15.ofRat (1 / 4) := by decide +kernel
private theorem gl3_m4 : gl3Quad (fun x => x ^ 4) = QSqrt15.ofRat (1 / 5) := by decide +kernel
private theorem gl3_m5 : gl3Quad (fun x => x ^ 5) = QSqrt15.ofRat (1 / 6) := by decide +kernel

theorem gl3_exact_through_degree5 (a0 a1 a2 a3 a4 a5 : Rat) :
    let poly (x : QSqrt15) :=
      QSqrt15.ofRat a0 * (x ^ 0) + QSqrt15.ofRat a1 * (x ^ 1) + QSqrt15.ofRat a2 * (x ^ 2) +
      QSqrt15.ofRat a3 * (x ^ 3) + QSqrt15.ofRat a4 * (x ^ 4) + QSqrt15.ofRat a5 * (x ^ 5)
    gl3Quad poly = QSqrt15.ofRat (a0 + a1 / 2 + a2 / 3 + a3 / 4 + a4 / 5 + a5 / 6) := by
  dsimp only
  rw [gl3_add, gl3_add, gl3_add, gl3_add, gl3_add]
  rw [gl3_smul, gl3_smul, gl3_smul, gl3_smul, gl3_smul, gl3_smul]
  rw [gl3_m0, gl3_m1, gl3_m2, gl3_m3, gl3_m4, gl3_m5]
  apply QSqrt15.ext <;> simp only [q15_add, q15_mul, QSqrt15.ofRat, QSqrt15.add, QSqrt15.mul] <;> grind

end TriBodyVol1
