-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib

@[expose] public section

/-! The double mapping cylinder as a quotient with explicit normal forms.
A point is on either end, or is an interior point of a unique segment. -/
noncomputable section
namespace DoubleCyl
open Topology Set
open scoped unitInterval
variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
    (f : C(L,W)) (g : C(L,A))

abbrev J := ↥(Ioo (0 : I) 1)

def D (_ : C(L,W)) (_ : C(L,A)) : Type := W ⊕ A ⊕ (L × J)

def left (w : W) : D f g := Sum.inl w
def right (a : A) : D f g := Sum.inr (.inl a)
def center (l : L) (t : J) : D f g := Sum.inr (.inr (l,t))

def mid (z : L × I) : D f g :=
  if h : z.2 = 0 then left f g (f z.1) else
    if k : z.2 = 1 then right f g (g z.1) else
      center f g z.1 ⟨z.2, lt_of_le_of_ne unitInterval.nonneg' (Ne.symm h),
        lt_of_le_of_ne unitInterval.le_one' k⟩

def π : W ⊕ A ⊕ (L × I) → D f g :=
  Sum.elim (left f g) (Sum.elim (right f g) (mid f g))

instance : TopologicalSpace (D f g) := TopologicalSpace.coinduced (π f g) inferInstance

@[simp] theorem mid_zero (l : L) : mid f g (l,0) = left f g (f l) := by simp [mid]
@[simp] theorem mid_one (l : L) : mid f g (l,1) = right f g (g l) := by simp [mid]
@[simp] theorem mid_center (l : L) (t : J) : mid f g (l,t.val) = center f g l t := by
  simp [mid,t.prop.1.ne',t.prop.2.ne]

theorem cases {P : D f g → Prop} (x : D f g)
    (hw : ∀ w, P (left f g w)) (ha : ∀ a, P (right f g a))
    (hz : ∀ l t, P (center f g l t)) : P x := by
  change W ⊕ A ⊕ (L × J) at x
  rcases x with w|a|⟨l,t⟩
  · exact hw w
  · exact ha a
  · exact hz l t

theorem quotient : IsQuotientMap (π f g) := by
  refine ⟨⟨rfl⟩,?_⟩
  intro x
  apply cases f g x
  · exact fun w => ⟨.inl w,rfl⟩
  · exact fun a => ⟨.inr (.inl a),rfl⟩
  · exact fun l t => ⟨.inr (.inr (l,t.val)),mid_center f g l t⟩

theorem left_cont : Continuous (left f g) := (quotient f g).continuous.comp continuous_inl
theorem right_cont : Continuous (right f g) :=
  (quotient f g).continuous.comp (continuous_inr.comp continuous_inl)
theorem mid_cont : Continuous (mid f g) :=
  (quotient f g).continuous.comp (continuous_inr.comp continuous_inr)
theorem center_cont : Continuous (fun z : L × J => center f g z.1 z.2) := by
  simpa only [Function.comp_def,mid_center] using
    (mid_cont f g).comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd) :
      Continuous (fun z : L × J => (z.1,z.2.val)))

instance compact [CompactSpace L] [CompactSpace W] [CompactSpace A] : CompactSpace (D f g) :=
  (quotient f g).surjective.compactSpace (quotient f g).continuous

variable {Z : Type} [TopologicalSpace Z]

theorem continuous_iff (h : D f g → Z) : Continuous h ↔
    Continuous (h ∘ left f g) ∧ Continuous (h ∘ right f g) ∧ Continuous (h ∘ mid f g) := by
  rw [(quotient f g).continuous_iff]
  rw [continuous_sum_dom,continuous_sum_dom]
  rfl

variable (a : C(W,Z)) (b : C(A,Z)) (c : C(L × I,Z))
    (h0 : ∀ l, c (l,0) = a (f l)) (h1 : ∀ l, c (l,1) = b (g l))

def eval : D f g → Z :=
  Sum.elim a (Sum.elim b (fun z : L × J => c (z.1,z.2.val)))

include h0 h1 in
theorem eval_mid (z : L × I) : eval f g a b c (mid f g z) = c z := by
  rcases z with ⟨l,t⟩
  by_cases h : t = 0
  · subst t; rw [mid_zero, h0]; rfl
  by_cases k : t = 1
  · subst t; rw [mid_one, h1]; rfl
  simp [mid,h,k,center,eval]

def desc (_h0 : ∀ l, c (l,0) = a (f l)) (_h1 : ∀ l, c (l,1) = b (g l)) : C(D f g,Z) :=
  ⟨eval f g a b c,by
    rw [continuous_iff]
    exact ⟨a.continuous,b.continuous,by
      rw [show eval f g a b c ∘ mid f g = c from funext (eval_mid f g a b c _h0 _h1)]
      exact c.continuous⟩⟩

@[simp] theorem desc_left (w : W) : desc f g a b c h0 h1 (left f g w) = a w := rfl
@[simp] theorem desc_right (y : A) : desc f g a b c h0 h1 (right f g y) = b y := rfl
@[simp] theorem desc_mid (z : L × I) : desc f g a b c h0 h1 (mid f g z) = c z :=
  eval_mid f g a b c h0 h1 z

end DoubleCyl
