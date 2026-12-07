import Init.Data.Rat.Lemmas

namespace TriBodyVol1

@[ext]
structure Vec3 (R : Type u) where
  x : R
  y : R
  z : R
  deriving DecidableEq, Repr

@[simp] def dot3 {R : Type u} [Add R] [Mul R] (a b : Vec3 R) : R :=
  a.x * b.x + a.y * b.y + a.z * b.z

@[simp] def sqNorm3 {R : Type u} [Add R] [Mul R] (a : Vec3 R) : R := dot3 a a

@[simp] def cross3 {R : Type u} [Sub R] [Mul R] (a b : Vec3 R) : Vec3 R :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

@[simp] def add3 {R : Type u} [Add R] (a b : Vec3 R) : Vec3 R :=
  ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩

@[simp] def sub3 {R : Type u} [Sub R] (a b : Vec3 R) : Vec3 R :=
  ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

@[simp] def smul3 {R : Type u} [Mul R] (c : R) (a : Vec3 R) : Vec3 R :=
  ⟨c * a.x, c * a.y, c * a.z⟩

@[simp] def zero3 {R : Type u} [OfNat R 0] : Vec3 R := ⟨0, 0, 0⟩

@[ext]
structure Vec4 (R : Type u) where
  u1 : R
  u2 : R
  u3 : R
  u4 : R
  deriving DecidableEq, Repr

@[simp] def dot4 {R : Type u} [Add R] [Mul R] (a b : Vec4 R) : R :=
  a.u1 * b.u1 + a.u2 * b.u2 + a.u3 * b.u3 + a.u4 * b.u4

@[simp] def sqNorm4 {R : Type u} [Add R] [Mul R] (a : Vec4 R) : R := dot4 a a

@[simp] def add4 {R : Type u} [Add R] (a b : Vec4 R) : Vec4 R :=
  ⟨a.u1 + b.u1, a.u2 + b.u2, a.u3 + b.u3, a.u4 + b.u4⟩

@[simp] def sub4 {R : Type u} [Sub R] (a b : Vec4 R) : Vec4 R :=
  ⟨a.u1 - b.u1, a.u2 - b.u2, a.u3 - b.u3, a.u4 - b.u4⟩

@[simp] def smul4 {R : Type u} [Mul R] (c : R) (a : Vec4 R) : Vec4 R :=
  ⟨c * a.u1, c * a.u2, c * a.u3, c * a.u4⟩

@[simp] def jb4 {R : Type u} [Add R] [Sub R] [Mul R] (u up : Vec4 R) : R :=
  u.u4 * up.u1 - u.u3 * up.u2 + u.u2 * up.u3 - u.u1 * up.u4

@[ext]
structure Mat2 (R : Type u) where
  a11 : R
  a12 : R
  a21 : R
  a22 : R
  deriving DecidableEq, Repr

@[simp] def det2 {R : Type u} [Sub R] [Mul R] (m : Mat2 R) : R :=
  m.a11 * m.a22 - m.a12 * m.a21

@[simp] def mul2 {R : Type u} [Add R] [Mul R] (m n : Mat2 R) : Mat2 R :=
  ⟨m.a11 * n.a11 + m.a12 * n.a21, m.a11 * n.a12 + m.a12 * n.a22,
   m.a21 * n.a11 + m.a22 * n.a21, m.a21 * n.a12 + m.a22 * n.a22⟩

@[simp] def eye2 {R : Type u} [OfNat R 0] [OfNat R 1] : Mat2 R := ⟨1, 0, 0, 1⟩

@[ext]
structure QSqrt15 where
  re : Rat
  im : Rat
  deriving DecidableEq, Repr

namespace QSqrt15
@[simp] def ofRat (q : Rat) : QSqrt15 := ⟨q, 0⟩
@[simp] def add (a b : QSqrt15) : QSqrt15 := ⟨a.re + b.re, a.im + b.im⟩
@[simp] def sub (a b : QSqrt15) : QSqrt15 := ⟨a.re - b.re, a.im - b.im⟩
@[simp] def neg (a : QSqrt15) : QSqrt15 := ⟨-a.re, -a.im⟩
@[simp] def mul (a b : QSqrt15) : QSqrt15 :=
  ⟨a.re * b.re + 15 * a.im * b.im, a.re * b.im + a.im * b.re⟩
def pow (a : QSqrt15) : Nat → QSqrt15
  | 0 => ofRat 1
  | n + 1 => mul a (pow a n)
instance : Add QSqrt15 := ⟨add⟩
instance : Sub QSqrt15 := ⟨sub⟩
instance : Neg QSqrt15 := ⟨neg⟩
instance : Mul QSqrt15 := ⟨mul⟩
instance : HPow QSqrt15 Nat QSqrt15 := ⟨pow⟩
instance (n : Nat) : OfNat QSqrt15 n := ⟨ofRat n⟩
end QSqrt15

@[ext]
structure Q2Cbrt where
  c0 : Rat
  c1 : Rat
  c2 : Rat
  deriving DecidableEq, Repr

namespace Q2Cbrt
@[simp] def ofRat (q : Rat) : Q2Cbrt := ⟨q, 0, 0⟩
@[simp] def cbrt2 : Q2Cbrt := ⟨0, 1, 0⟩
@[simp] def add (a b : Q2Cbrt) : Q2Cbrt := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩
@[simp] def sub (a b : Q2Cbrt) : Q2Cbrt := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩
@[simp] def neg (a : Q2Cbrt) : Q2Cbrt := ⟨-a.c0, -a.c1, -a.c2⟩
@[simp] def mul (a b : Q2Cbrt) : Q2Cbrt :=
  ⟨a.c0 * b.c0 + 2 * (a.c1 * b.c2 + a.c2 * b.c1),
   a.c0 * b.c1 + a.c1 * b.c0 + 2 * (a.c2 * b.c2),
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0⟩
def pow (a : Q2Cbrt) : Nat → Q2Cbrt
  | 0 => ofRat 1
  | n + 1 => mul a (pow a n)
instance : Add Q2Cbrt := ⟨add⟩
instance : Sub Q2Cbrt := ⟨sub⟩
instance : Neg Q2Cbrt := ⟨neg⟩
instance : Mul Q2Cbrt := ⟨mul⟩
instance : HPow Q2Cbrt Nat Q2Cbrt := ⟨pow⟩
instance (n : Nat) : OfNat Q2Cbrt n := ⟨ofRat n⟩
end Q2Cbrt

theorem rat_div_le_of_mul_le {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    a / b ≤ c / d := by
  have hinv : 0 < b⁻¹ * d⁻¹ := Rat.mul_pos (Rat.inv_pos.mpr hb) (Rat.inv_pos.mpr hd)
  have hm := Rat.mul_le_mul_of_nonneg_left h (by grind : 0 ≤ b⁻¹ * d⁻¹)
  have hl : (b⁻¹ * d⁻¹) * (a * d) = a / b := by grind
  have hr : (b⁻¹ * d⁻¹) * (c * b) = c / d := by grind
  rw [hl, hr] at hm
  exact hm

theorem rat_mul_le_mul {a a' b b' : Rat}
    (ha : 0 ≤ a) (haa : a ≤ a') (hb' : 0 ≤ b') (hbb : b ≤ b') :
    a * b ≤ a' * b' := by
  have t1 := Rat.mul_nonneg (by grind : 0 ≤ a' - a) hb'
  have t2 := Rat.mul_nonneg ha (by grind : 0 ≤ b' - b)
  grind

theorem rat_sq_le_of_bound {x b : Rat} (hlo : -b ≤ x) (hhi : x ≤ b) :
    x * x ≤ b * b := by
  by_cases h0 : 0 ≤ x
  · exact rat_mul_le_mul h0 hhi (by grind) hhi
  · have hnx : 0 ≤ -x := by grind
    have hnb : -x ≤ b := by grind
    have hm := rat_mul_le_mul hnx hnb (by grind) hnb
    grind


def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have hinv : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  have hm := Rat.mul_nonneg ha (by grind : 0 ≤ b⁻¹)
  have heq : a / b = a * b⁻¹ := by grind
  rw [heq]; exact hm

theorem field_mul_ne_zero {K : Type u} [Lean.Grind.Field K] {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have hinv : (a * b) * (a⁻¹ * b⁻¹) = 1 := by grind
  rw [h] at hinv; grind

end TriBodyVol1

