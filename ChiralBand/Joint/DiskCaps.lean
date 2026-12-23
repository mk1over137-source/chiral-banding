module

public import ChiralBand.Joint.LensTower

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

noncomputable section
open LensTower Metric
open Topology Filter Set

namespace DiskCaps

abbrev D := ↥(closedBall (0 : ℂ) 1)
def Pair (_n : ℕ) := S3 × D
variable {n : ℕ}

instance : TopologicalSpace (Pair n) := inferInstanceAs (TopologicalSpace (S3 × D))
instance : CompactSpace (Pair n) := inferInstanceAs (CompactSpace (S3 × D))
instance : T2Space (Pair n) := inferInstanceAs (T2Space (S3 × D))

def twist (n : ℕ) (g : Circle) (x : S3 × D) : S3 × D :=
  (⟨(g : ℂ) • x.1.val, by
    rw [mem_sphere_zero_iff_norm, norm_smul, g.norm_coe, one_mul]
    exact mem_sphere_zero_iff_norm.mp x.1.prop⟩,
   ⟨(g : ℂ)^n * x.2.val, by
    rw [mem_closedBall_zero_iff, norm_mul, norm_pow, g.norm_coe, one_pow, one_mul]
    exact mem_closedBall_zero_iff.mp x.2.prop⟩)

instance : MulAction Circle (Pair n) where
  smul := twist n
  one_smul x := by
    change twist n 1 x = x
    apply Prod.ext <;> apply Subtype.ext <;> simp [twist]
  mul_smul g h x := by
    change twist n (g*h) x = twist n g (twist n h x)
    apply Prod.ext <;> apply Subtype.ext <;> simp [twist, mul_smul, mul_pow, mul_assoc]

instance : ProperSMul Circle (Pair n) := by
  constructor
  apply Continuous.isProperMap
  change Continuous (fun x : Circle × (S3 × D) => (twist n x.1 x.2, x.2))
  unfold twist
  fun_prop

abbrev Cap (n : ℕ) := Quotient (MulAction.orbitRel Circle (Pair n))
def q (n : ℕ) (x : S3 × D) : Cap n := Quotient.mk _ x

theorem qeq (n : ℕ) (x y : S3 × D) :
    q n x = q n y ↔ ∃ g : Circle, twist n g y = x := Quotient.eq

theorem qmap (n : ℕ) : IsQuotientMap (q n) :=
  (show IsQuotientMap (Quotient.mk (MulAction.orbitRel Circle (Pair n))) from
   isQuotientMap_quotient_mk')

def cube (z : D) : D := ⟨z.val ^ 3, by
  rw [mem_closedBall_zero_iff, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp z.prop)⟩

def onPair (x : S3 × D) : S3 × D := (x.1, cube x.2)

theorem twisted_cube (g : Circle) (x : S3 × D) :
    twist 9 g (onPair x) = onPair (twist 3 g x) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change (g : ℂ)^9 * x.2.val ^ 3 = ((g : ℂ)^3 * x.2.val)^3
  ring

def branch : Cap 3 → Cap 9 :=
  Quotient.lift (q 9 ∘ onPair) (by
    intro x y h
    obtain ⟨g,rfl⟩ := (show ∃ g : Circle, twist 3 g y = x from h)
    exact (qeq 9 _ _).mpr ⟨g, twisted_cube g y⟩)

theorem branch_continuous : Continuous branch := by
  apply (qmap 3).continuous_iff.mpr
  exact (qmap 9).continuous.comp (show Continuous onPair by unfold onPair cube; fun_prop)

def oneD : D := ⟨1, by simp⟩
def zeroD : D := ⟨0, by simp⟩

theorem qOne (n : ℕ) [NeZero n] (x y : S3) :
    q n (x,oneD) = q n (y,oneD) ↔
    ∃ g : rootsOfUnity n ℂ, (g.val : ℂ) • y.val = x.val := by
  rw [qeq]
  constructor
  · rintro ⟨g,hg⟩
    have h : (g : ℂ)^n * 1 = 1 := congrArg (fun p : S3 × D => p.2.val) hg
    rw [mul_one] at h
    exact ⟨⟨Circle.toUnits g, (mem_rootsOfUnity n _).mpr
      (Units.ext (by exact h))⟩, congrArg (fun p : S3 × D => p.1.val) hg⟩
  · rintro ⟨g,hg⟩
    let u : Circle := ⟨g.val, mem_sphere_zero_iff_norm.mpr
      (Complex.norm_eq_one_of_mem_rootsOfUnity g.prop)⟩
    refine ⟨u, Prod.ext (Subtype.ext hg) (Subtype.ext ?_)⟩
    change (g.val : ℂ)^n * 1 = 1
    rw [mul_one, ← Units.val_pow_eq_pow_val, (mem_rootsOfUnity n _).mp g.prop]
    rfl

def edge3 : L3 → Cap 3 := Quotient.lift (fun x => q 3 (x,oneD)) (by
  intro x y h
  obtain ⟨g,rfl⟩ := (show ∃ g : H, g • y = x from h)
  exact (qOne 3 _ _).mpr ⟨cubeSubgroup g,rfl⟩)

theorem branch_surjective : Function.Surjective branch := by
  intro y
  obtain ⟨⟨x,z⟩,rfl⟩ := (qmap 9).surjective y
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z.val (show 0 < 3 by decide)
  have h : w ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, ← pow_le_pow_iff_left₀ (norm_nonneg w) zero_le_one
      (show (3 : ℕ) ≠ 0 by decide), one_pow, ← norm_pow, hw]
    exact mem_closedBall_zero_iff.mp z.prop
  exact ⟨q 3 (x,⟨w,h⟩), congrArg (q 9) (Prod.ext rfl (Subtype.ext hw))⟩

theorem branch_quotient : IsQuotientMap branch :=
  .of_surjective_continuous branch_surjective branch_continuous

def core (n : ℕ) : Set (Cap n) := range fun x => q n (x,zeroD)

abbrev Mu := ↥(rootsOfUnity 3 ℂ)

def spin (g : Mu) (x : S3 × D) : S3 × D :=
  (x.1, ⟨(g.val : ℂ) * x.2.val, by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_eq_one_of_mem_rootsOfUnity g.prop, one_mul]
    exact mem_closedBall_zero_iff.mp x.2.prop⟩)

def deck (g : Mu) : Cap 3 → Cap 3 :=
  Quotient.lift (q 3 ∘ spin g) (by
    intro x y h
    obtain ⟨u, rfl⟩ := (show ∃ u : Circle, twist 3 u y = x from h)
    apply (qeq 3 _ _).mpr
    exact ⟨u, Prod.ext rfl (Subtype.ext (mul_left_comm _ _ _))⟩)

instance : MulAction Mu (Cap 3) where
  smul := deck
  one_smul x := by
    obtain ⟨y,rfl⟩ := (qmap 3).surjective x
    exact congrArg (q 3) (show spin 1 y = y from Prod.ext rfl (Subtype.ext (one_mul y.2.val)))
  mul_smul g h x := by
    obtain ⟨y,rfl⟩ := (qmap 3).surjective x
    exact congrArg (q 3) (show spin (g*h) y = spin g (spin h y) from
      Prod.ext rfl (Subtype.ext (mul_assoc (g.val : ℂ) (h.val : ℂ) y.2.val)))

instance : ContinuousConstSMul Mu (Cap 3) where
  continuous_const_smul g := (qmap 3).continuous_iff.mpr
    ((qmap 3).continuous.comp (show Continuous (spin g) by unfold spin; fun_prop))

end DiskCaps
