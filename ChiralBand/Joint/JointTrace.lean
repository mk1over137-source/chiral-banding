-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JointStrip
public import ChiralBand.Joint.CapTrace
public import ChiralBand.Joint.GlueCoverTwo

@[expose] public section

/-! The two adjunctions have disjoint shortened collars on their common trace. -/
noncomputable section
namespace Chiral.Joint
open Topology Set LensTower GlueCover Cap CapHomology.RealHandle
open scoped unitInterval

variable {W : Type} [TopologicalSpace W] (B : Adjunction W L9 1)

theorem end_open (a : I) : IsOpen (B.collar '' {z | z.2 < a}) := by
  rw [← B.quotient.isOpen_preimage,isOpen_sum_iff]
  change IsOpen (B.collar ⁻¹' (B.collar '' {z | z.2 < a})) ∧
    IsOpen (B.handle ⁻¹' (B.collar '' {z | z.2 < a}))
  rw [preimage_image_eq _ B.embedded]
  refine ⟨isOpen_lt continuous_snd continuous_const,?_⟩
  rw [show B.handle ⁻¹' (B.collar '' {z | z.2 < a}) = ∅ by
    apply eq_empty_of_forall_notMem
    rintro ⟨z,t⟩ ⟨p,hp,e⟩
    have h : p.2 = 1 := congrArg Prod.snd ((B.seam _ z t).mp e).1
    exact (not_lt.mpr unitInterval.le_one') (show (1 : I) < a from h ▸ hp)]
  exact isOpen_empty

theorem scaled_times {a : I} (ha : 0 < a) (t : I) :
    (∃ s : I, s ≠ 1 ∧ a * s = t) ↔ t < a := by
  constructor
  · rintro ⟨s,hs,rfl⟩
    have u : s.val < 1 := lt_of_le_of_ne s.prop.2 (fun e => hs (Subtype.ext e))
    exact show a.val * s.val < a.val from by
      simpa only [mul_one] using mul_lt_mul_of_pos_left u (show 0 < a.val from ha)
  · intro h
    have u : t.val / a.val < 1 := (div_lt_one (show 0 < a.val from ha)).mpr h
    let s : I := ⟨t.val / a.val,div_nonneg t.prop.1 a.prop.1,u.le⟩
    exact ⟨s,(show s < 1 from u).ne,Subtype.ext (mul_div_cancel₀ _ (show 0 < a.val from ha).ne')⟩

def shortEnd (a : I) (ha : 0 < a) : Sleeve B.incoming where
  map := ⟨fun z => B.collar (z.1,a*z.2),by fun_prop⟩
  injective := by
    rintro ⟨x,s⟩ ⟨y,t⟩ e
    obtain ⟨p,q⟩ := Prod.mk.inj (B.embedded e)
    exact Prod.ext p (Subtype.ext (mul_left_cancel₀ (show 0 < a.val from ha).ne'
      (show a.val * s.val = a.val * t.val from congrArg Subtype.val q)))
  zero := by
    intro x
    change B.collar (x,a*0) = B.collar (x,0)
    rw [mul_zero]
  opened := by
    convert end_open B a using 1
    ext w
    constructor
    · rintro ⟨x,t,ht,rfl⟩
      exact ⟨(x,a*t),(scaled_times ha _).mp ⟨t,ht,rfl⟩,rfl⟩
    · rintro ⟨⟨x,t⟩,ht,rfl⟩
      obtain ⟨s,hs,rfl⟩ := (scaled_times ha t).mpr ht
      exact ⟨x,s,hs,rfl⟩

theorem short_inside {U : Set W} (hu : IsOpen U) (h : range B.incoming ⊆ U) :
    ∃ c : Sleeve B.incoming, range c.map ⊆ U := by
  have h0 : (univ : Set L9) ×ˢ ({0} : Set I) ⊆ B.collar ⁻¹' U := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    change t = 0 at ht
    subst t
    exact h ⟨x,rfl⟩
  obtain ⟨u,v,_,hv,hu',hv',e⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (hu.preimage B.collar.continuous) h0
  obtain ⟨b,hb,hs⟩ := exists_Ico_subset_of_mem_nhds'
    (hv.mem_nhds (hv' (mem_singleton (0 : I)))) zero_lt_one
  obtain ⟨a,ha,hab⟩ := exists_between hb.1
  refine ⟨shortEnd B a ha,?_⟩
  rintro _ ⟨⟨x,t⟩,rfl⟩
  exact e (show (x,a*t) ∈ u ×ˢ v from ⟨hu' (mem_univ _),
    hs ⟨unitInterval.nonneg',unitInterval.mul_le_left.trans_lt hab⟩⟩)

variable {L : Type} [TopologicalSpace L] {f : Fin 2 → C(L,W)}

def combine (c : ∀ i, Sleeve (f i))
    (h : Disjoint (range (c 0).map) (range (c 1).map)) : Sleeve (both f) where
  map := ⟨fun z => (c z.1.1).map (z.1.2,z.2),
    (both (fun i => (c i).map)).continuous.comp (Homeomorph.prodAssoc (Fin 2) L I).continuous⟩
  injective := by
    rintro ⟨⟨i,x⟩,s⟩ ⟨⟨j,y⟩,t⟩ e
    change (c i).map (x,s) = (c j).map (y,t) at e
    by_cases u : i = j
    · subst j
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((c i).injective e)
      rfl
    fin_cases i <;> fin_cases j
    · exact (u rfl).elim
    · exact (disjoint_left.mp h ⟨_,rfl⟩ ⟨_,e.symm⟩).elim
    · exact (disjoint_left.mp h ⟨_,rfl⟩ ⟨_,e⟩).elim
    · exact (u rfl).elim
  zero := fun x => (c x.1).zero x.2
  opened := by
    convert isOpen_iUnion (fun i => (c i).opened) using 1
    ext w
    simp only [mem_ofPred_eq,mem_iUnion]
    exact ⟨fun ⟨⟨i,x⟩,t,ht,e⟩ => ⟨i,x,t,ht,e⟩,fun ⟨i,x,t,ht,e⟩ => ⟨(i,x),t,ht,e⟩⟩

theorem traceSleeve (M : Dual.Pair) : Nonempty (Sleeve (both (bottom M.trace))) := by
  obtain ⟨u,v,ou,ov,hu,hv,hd⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_range M.first.incoming.continuous) (isCompact_range M.second.incoming.continuous)
    (endsSeparate M)
  obtain ⟨a,ha⟩ := short_inside M.first ou hu
  obtain ⟨b,hb⟩ := short_inside M.second ov hv
  let c : ∀ i, Sleeve (bottom M.trace i) :=
    Fin.cases a (fun j => Fin.cases b (fun k => Fin.elim0 k) j)
  exact ⟨combine c (hd.mono ha hb)⟩

end Chiral.Joint
