-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CornerCurve

@[expose] public section

noncomputable section
namespace Chiral.SmoothData
open ChiralBand BandCharts Filter Set Topology
open scoped ContDiff

structure Rails (R : SmoothData) where
  a : C(ℝ,ℝ × ℝ)
  b : C(ℝ,ℝ × ℝ)
  sep : ∀ x, (a x).1 < (b x).1
  a0 : ∀ x ∈ Icc (0:ℝ) 1, a x = (0,0)
  b0 : ∀ x ∈ Icc (0:ℝ) 1, b x = (1,0)
  left : ∀ s ∈ Icc (0:ℝ) 1, ∀ᶠ t in 𝓝 s, R.e ((t,(a t).1),(a t).2) ∈ R.K
  right : ∀ s ∈ Icc (0:ℝ) 1, ∀ᶠ t in 𝓝 s, R.e ((t,(b t).1),(b t).2) ∈ R.K

theorem rails (R : SmoothData) : Nonempty (Rails R) := by
  obtain ⟨a,ha,da,la⟩ := R.extended (j := 0) (by simp [EdgeY])
  obtain ⟨b,hb,db,lb⟩ := R.extended (j := 1) (by simp [EdgeY])
  exact ⟨⟨a,b,fun x ↦ by linarith [(abs_lt.mp (da x)).2,(abs_lt.mp (db x)).1],ha,hb,la,lb⟩⟩

namespace Rails
variable {R : SmoothData} (D : Rails R)

def expand (p : A) : A :=
  ((p.1.1,(D.a p.1.1).1 + ((D.b p.1.1).1 - (D.a p.1.1).1) * p.1.2),
    p.2 + (D.a p.1.1).2 + ((D.b p.1.1).2 - (D.a p.1.1).2) * p.1.2)

def reverse (p : A) : A :=
  let r := (p.1.2 - (D.a p.1.1).1) / ((D.b p.1.1).1 - (D.a p.1.1).1)
  ((p.1.1,r),p.2 - (D.a p.1.1).2 - ((D.b p.1.1).2 - (D.a p.1.1).2) * r)

def changeChart : A ≃ₜ A where
  toFun := D.expand
  invFun := D.reverse
  left_inv := by
    rintro ⟨⟨x,y⟩,z⟩
    have h := sub_ne_zero.mpr (D.sep x).ne'
    simp only [expand,reverse,add_sub_cancel_left,mul_div_cancel_left₀ _ h,Prod.mk.injEq]
    simp only [true_and]; ring
  right_inv := by
    rintro ⟨⟨x,y⟩,z⟩
    have h := sub_ne_zero.mpr (D.sep x).ne'
    simp only [expand,reverse,mul_div_cancel₀ _ h,Prod.mk.injEq]
    simp only [true_and]; constructor <;> ring
  continuous_toFun := by unfold expand; fun_prop
  continuous_invFun := by
    unfold reverse
    fun_prop (disch := intro x; exact sub_ne_zero.mpr (D.sep _).ne')

theorem fixed (p : A) (hp : p ∈ box R.a) : D.changeChart p = p := by
  change D.expand p = p
  simp [expand,D.a0 _ hp.1.1,D.b0 _ hp.1.1]

def extChart := D.changeChart.toOpenPartialHomeomorph.trans R.e

theorem fixed_source : box R.a ⊆ D.extChart.source := by
  intro p hp
  refine ⟨trivial,?_⟩
  change D.changeChart p ∈ R.e.source
  rw [D.fixed p hp]
  exact R.source hp

theorem agree : Set.EqOn D.extChart R.e (box R.a) :=
  fun p hp ↦ congrArg R.e (D.fixed p hp)

theorem along {s j : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hj : j ∈ EdgeY) :
    ∀ᶠ t in 𝓝 s, D.extChart (edge t j) ∈ R.K := by
  rcases (show j = 0 ∨ j = 1 from hj) with rfl|rfl
  · filter_upwards [D.left _ hs] with t ht
    change R.e (D.expand (edge t 0)) ∈ R.K
    simpa [expand,edge] using ht
  · filter_upwards [D.right _ hs] with t ht
    change R.e (D.expand (edge t 1)) ∈ R.K
    simpa [expand,edge] using ht

end Rails
end Chiral.SmoothData
