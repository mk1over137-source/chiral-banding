-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.GlueCoverMap
public import ChiralBand.Joint.GlueCoverTwo

@[expose] public section

/-! Pinching the trace and one entire cap to the cone vertex.
A flat interval in the reparametrization separates the two supports. -/
noncomputable section
namespace Chiral.Pinch
open DoubleCyl GlueCover
open scoped unitInterval

variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]

abbrev pt (L : Type) [TopologicalSpace L] := ContinuousMap.const L ()
abbrev Cone (g : C(L,A)) := D (pt L) g
def vertex (g : C(L,A)) : Cone g := left (pt L) g ()

def delay : C(I,I) :=
  ⟨fun t => ⟨max 0 (2 * t.val - 1), le_max_left _ _,
    max_le zero_le_one (by linarith [t.prop.2])⟩,by fun_prop⟩

@[simp] theorem delay_zero : delay 0 = 0 := by
  apply Subtype.ext
  change max (0:ℝ) (2 * 0 - 1) = 0
  norm_num

@[simp] theorem delay_one : delay 1 = 1 := by
  apply Subtype.ext
  change max (0:ℝ) (2 * 1 - 1) = 1
  norm_num

theorem delay_low {t : I} (h : t.val < 1/2) : delay t = 0 := by
  exact Subtype.ext (max_eq_left (show 2 * t.val - 1 ≤ 0 by linarith))

variable (f : C(Fin 2 × L,W)) (g : C(L,A)) (i : Fin 2)

def onCap : C(Fin 2 × A,Cone g) :=
  both fun j => if j = i then ⟨right (pt L) g,right_cont _ _⟩
    else ContinuousMap.const _ (vertex g)

def onSeam (d : C(I,I)) : C((Fin 2 × L) × I,Cone g) :=
  (both fun j => if j = i then
    (⟨fun z : L × I => mid (pt L) g (z.1,d z.2),
      (mid_cont _ _).comp (continuous_fst.prodMk (d.continuous.comp continuous_snd))⟩ :
      C(L × I,Cone g))
    else ContinuousMap.const _ (vertex g)).comp
      ⟨fun z => (z.1.1,z.1.2,z.2),by fun_prop⟩

@[simp] theorem onCap_apply (j : Fin 2) (a : A) :
    onCap g i (j,a) = if j = i then right (pt L) g a else vertex g := by
  unfold onCap
  rw [both_apply]
  split <;> rfl

@[simp] theorem onSeam_apply (d : C(I,I)) (j : Fin 2) (l : L) (t : I) :
    onSeam g i d ((j,l),t) = if j = i then mid (pt L) g (l,d t) else vertex g := by
  unfold onSeam
  rw [ContinuousMap.comp_apply]
  simp only [ContinuousMap.coe_mk,both_apply]
  split <;> rfl

def deform (d : C(I,I)) (h₀ : d 0 = 0) (h₁ : d 1 = 1) :
    C(D f (two g),Cone g) :=
  desc f (two g) (ContinuousMap.const _ (vertex g)) (onCap g i) (onSeam g i d)
    (by rintro ⟨j,l⟩; rw [onSeam_apply,h₀,mid_zero]; split <;> rfl)
    (by rintro ⟨j,l⟩; rw [onSeam_apply,h₁,mid_one,two_apply,onCap_apply])

def pinch := deform f g i delay delay_zero delay_one

@[simp] theorem pinch_left (w : W) :
    pinch f g i (left f (two g) w) = vertex g := rfl

@[simp] theorem pinch_right (j : Fin 2) (a : A) :
    pinch f g i (right f (two g) (j,a)) =
      if j = i then right (pt L) g a else vertex g := onCap_apply _ _ _ _

@[simp] theorem pinch_mid (j : Fin 2) (l : L) (t : I) :
    pinch f g i (mid f (two g) ((j,l),t)) =
      if j = i then mid (pt L) g (l,delay t) else vertex g := by
  unfold pinch deform
  rw [desc_mid,onSeam_apply]

@[simp] theorem pinch_center (j : Fin 2) (l : L) (t : J) :
    pinch f g i (center f (two g) (j,l) t) =
      if j = i then mid (pt L) g (l,delay t.val) else vertex g := by
  rw [← mid_center,pinch_mid]

def plain := deform f g i (ContinuousMap.id I) rfl rfl

def height (x : D f (two g)) : ℝ := (level (pt L) g (plain f g i x)).val

theorem continuous_height : Continuous (height f g i) :=
  continuous_subtypeVal.comp ((level_cont _ _).comp (plain f g i).continuous)

@[simp] theorem height_left (w : W) : height f g i (left f (two g) w) = 0 := rfl

@[simp] theorem height_right (j : Fin 2) (a : A) :
    height f g i (right f (two g) (j,a)) = if j = i then 1 else 0 := by
  unfold height plain deform
  rw [desc_right,onCap_apply]
  split <;> rfl

@[simp] theorem height_center (j : Fin 2) (l : L) (t : J) :
    height f g i (center f (two g) (j,l) t) = if j = i then t.val.val else 0 := by
  unfold height plain deform
  rw [← mid_center,desc_mid,onSeam_apply]
  split
  · rw [level_mid]; rfl
  · rfl

def off : Set (D f (two g)) := {x | height f g i x < 1/2}

theorem open_off : IsOpen (off f g i) :=
  isOpen_lt (continuous_height f g i) continuous_const

theorem pinch_off {x : D f (two g)} (h : x ∈ off f g i) :
    pinch f g i x = vertex g := by
  revert h
  apply DoubleCyl.cases f (two g) x
  · intro w _; rfl
  · rintro ⟨j,a⟩ h
    change height f g i _ < 1/2 at h
    rw [height_right] at h
    rw [pinch_right]
    split_ifs at * <;> first | rfl | norm_num at h
  · rintro ⟨j,l⟩ t h
    change height f g i _ < 1/2 at h
    rw [height_center] at h
    rw [pinch_center]
    split_ifs at *
    · rw [delay_low h,mid_zero]; rfl
    · rfl

theorem off_cover (j : Fin 2) (h : i ≠ j) :
    off f g i ∪ off f g j = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  apply DoubleCyl.cases f (two g) x
  · intro w; simp [off]
  · rintro ⟨u,a⟩
    by_cases e : u = i
    · subst u; right; simp [off,h]
    · left; simp [off,e]
  · rintro ⟨u,l⟩ t
    by_cases e : u = i
    · subst u; right; simp [off,h]
    · left; simp [off,e]

end Chiral.Pinch
