-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JoinClass

@[expose] public section

/-! Cutting the delayed collar at parameter 3/4 lands in the overlap. -/
noncomputable section
namespace Chiral.HopfSurj
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open Pinch Relative Orient Join LocalLift
open FreePlug FreePlug.Detect
open DoubleCyl
open scoped unitInterval

variable {L A : Type} [TopologicalSpace L] [TopologicalSpace A] (g : C(L,A))

abbrev up := U (pt L) g
abbrev down := DoubleCyl.V (pt L) g

def cut : I := ⟨3/4, by norm_num, by norm_num⟩

def first : C(I,I) :=
  ⟨fun t => ⟨3 * t.val / 4, by linarith [t.prop.1], by linarith [t.prop.2]⟩,by fun_prop⟩

def last : C(I,I) :=
  ⟨fun t => ⟨(3+t.val)/4, by linarith [t.prop.1], by linarith [t.prop.2]⟩,by fun_prop⟩

theorem first_ne (t : I) : delay (first t) ≠ 1 := by
  have h : max (0 : ℝ) (2 * (3*t.val / 4) - 1) < 1 :=
    max_lt zero_lt_one (by linarith [t.prop.2])
  exact fun e => h.ne (congrArg Subtype.val e)

theorem last_ne (t : I) : delay (last t) ≠ 0 := by
  have h : 0 < max (0 : ℝ) (2 * ((3+t.val)/4) - 1) :=
    lt_max_of_lt_right (by linarith [t.prop.1])
  exact fun e => h.ne' (congrArg Subtype.val e)

theorem first_start : first 0 = 0 := by
  apply Subtype.ext
  change 3 * (0:ℝ) / 4 = 0
  norm_num

theorem first_end : first 1 = cut := by
  apply Subtype.ext
  change 3 * (1:ℝ) / 4 = 3/4
  norm_num

theorem last_start : last 0 = cut := by
  apply Subtype.ext
  change (3+(0:ℝ)) / 4 = 3/4
  norm_num

theorem last_end : last 1 = 1 := by
  apply Subtype.ext
  change (3+(1:ℝ)) / 4 = 1
  norm_num

def slide (L : Type) [TopologicalSpace L] (d : C(I,I)) : C(L × I,L × I) :=
  ⟨fun x => (x.1,d x.2),continuous_fst.prodMk (d.continuous.comp continuous_snd)⟩

theorem slide_slice (L : Type) [TopologicalSpace L] (d : C(I,I)) (t : I) :
    (slide L d).comp (slice L t) = slice L (d t) := rfl

def upper : C(L × I,↥(up g)) :=
  ⟨fun x => ⟨radial g (slide L first x), (mid_mem_U _ _ _).mpr (first_ne x.2)⟩,
    ((radial g).continuous.comp (slide L first).continuous).subtype_mk _⟩

def lower : C(L × I,↥(down g)) :=
  ⟨fun x => ⟨radial g (slide L last x), (mid_mem_V _ _ _).mpr (last_ne x.2)⟩,
    ((radial g).continuous.comp (slide L last).continuous).subtype_mk _⟩

def equator : C(L,↥(up g ∩ down g)) :=
  ⟨fun x => ⟨radial g (x,cut),(mid_mem_U _ _ _).mpr (first_end ▸ first_ne 1),
    (mid_mem_V _ _ _).mpr (last_start ▸ last_ne 0)⟩,
    ((radial g).continuous.comp (slice L cut).continuous).subtype_mk _⟩

theorem equator_left : (rO (pt L) g).comp (equator g) = ContinuousMap.id L :=
  ContinuousMap.ext fun x => rO_mid _ _ (x,delay cut) _

def apex : ↥(up g) := ⟨vertex g,left_mem _ _ _⟩

def base : C(A,↥(down g)) :=
  ⟨fun a => ⟨includeCap g a,right_mem _ _ _⟩,(includeCap g).continuous.subtype_mk _⟩

end Chiral.HopfSurj
