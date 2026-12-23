-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.RadialSlice

@[expose] public section

/-! An arbitrary mesh on the model simplex can be realized by a natural
operation acting by the identity on cycles modulo boundaries. -/
noncomputable section
namespace CapHomology.Mesh.Radial
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial Universal

theorem gen_id (n : ℕ) (X : TopCat.{0}) :
    extend (gen (universal n)) X = 𝟙 _ := by
  apply gen_ext
  intro z
  rw [gen_extend,gen_map,post_universal,Category.comp_id]

theorem universal_eq {n m : ℕ} (u : Q ⟶ (chains (simplex n)).X m) :
    gen (universal n) ≫ extend u (simplex n) = u := by
  have h : realize (universal n) = 𝟙 _ := by
    unfold realize universal
    rw [Equiv.apply_symm_apply]
    rfl
  rw [gen_extend,h,singular.map_id,id_f,Category.comp_id]

def Adjusted (n : ℕ) (ε : ℝ) : Prop :=
  ∃ u ∈ fine (Delta n) n ε, ∃ p : Q ⟶ (chains (simplex n)).X (n+1),
    ∀ (X : TopCat.{0}) (z : Q ⟶ (chains X).X n), z ≫ (chains X).d n (n-1) = 0 →
      z ≫ extend u X - z = z ≫ extend p X ≫ (chains X).d (n+1) n

theorem adjusted_zero (ε : ℝ) (he : 0 < ε) : Adjusted 0 ε := by
  refine ⟨gen (universal 0),?_,0,?_⟩
  · apply Submodule.subset_span
    refine ⟨_,rfl,fun u v => ?_⟩
    have eq : u = v := Subsingleton.elim (α := Delta 0) u v
    rwa [eq,dist_self]
  · intro X z _
    have e : extend (n := 0) (k := 1) 0 X = 0 := by
      apply gen_ext
      intro s
      rw [gen_extend,Limits.zero_comp,Limits.comp_zero]
    rw [gen_id,e,Category.comp_id,sub_self,Limits.zero_comp,Limits.comp_zero]

theorem raise {n : ℕ} {ε : ℝ}
    (p : Q ⟶ (chains (simplex n)).X (n+1))
    (h : move ε (gen (universal (n+1)) +
      (gen (universal (n+1)) ≫ d (Delta (n+1)) n) ≫ extend p (simplex (n+1)))) :
    Adjusted (n+1) ε := by
  obtain ⟨u,hu,v,hv⟩ := h
  let A (X : TopCat.{0}) := extend u X - 𝟙 _ - (chains X).d (n+1) n ≫ extend p X
  have nat {X Y : TopCat.{0}} (f : X ⟶ Y) :
      A X ≫ (singular.map f).f (n+1) = (singular.map f).f (n+1) ≫ A Y := by
    unfold A
    rw [Preadditive.sub_comp,Preadditive.sub_comp,Preadditive.comp_sub,
      Preadditive.comp_sub,Category.id_comp,Category.comp_id,extend_nat,
      Category.assoc,extend_nat,← Category.assoc,← HomologicalComplex.Hom.comm,Category.assoc]
  have hh : v ≫ (chains (simplex (n+1))).d (n+2) (n+1) =
      gen (universal (n+1)) ≫ A (simplex (n+1)) := by
    unfold A
    rw [Preadditive.comp_sub,Preadditive.comp_sub,universal_eq,Category.comp_id,
      ← Category.assoc,sub_sub]
    exact hv.symm
  refine ⟨u,hu,v,?_⟩
  intro X z hz
  change z ≫ (chains X).d (n+1) n = 0 at hz
  rw [extend_boundary A nat v hh X]
  unfold A
  rw [Preadditive.comp_sub,Preadditive.comp_sub,Category.comp_id,
    ← Category.assoc,hz,Limits.zero_comp,sub_zero]

theorem arbitrary_mesh (n : ℕ) (ε : ℝ) (he : 0 < ε) : Adjusted n ε := by
  induction n generalizing ε with
  | zero => exact adjusted_zero ε he
  | succ n ih =>
    let X := simplex (n+1)
    let w := gen (universal (n+1))
    let b := w ≫ (chains X).d (n+1) n
    have hb : b ≫ (chains X).d n (n-1) = 0 := by
      unfold b
      rw [Category.assoc,d_comp_d,Limits.comp_zero]
    obtain ⟨δ,hd,hδ⟩ := shrink (X := Delta (n+1)) n ε he
    obtain ⟨η,hη,small⟩ := transfer (fine (Delta (n+1)) n δ) (fun z => by
      obtain ⟨r,hr,h⟩ := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous (realize z).hom.continuous) δ hd
      refine ⟨r,hr,fun y hy => ?_⟩
      apply Submodule.subset_span
      exact ⟨_,rfl,fun u v => h (hy u v)⟩) b
    obtain ⟨u,hu,p,hp⟩ := ih η hη
    apply raise p
    apply hδ
    change (w + b ≫ extend p X) ≫ (chains X).d (n+1) n ∈ fine (Delta (n+1)) n δ
    rw [Preadditive.add_comp,Category.assoc,← hp X b hb]
    change b + (b ≫ extend u X - b) ∈ fine (Delta (n+1)) n δ
    rw [add_comm b,sub_add_cancel]
    exact small u hu

end CapHomology.Mesh.Radial
