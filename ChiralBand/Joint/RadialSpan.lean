-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapMeshLocal

@[expose] public section

noncomputable section
namespace CapHomology.Mesh.Radial
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial Universal

variable {n : ℕ} {X : TopCat.{0}}

theorem gen_span (S : Submodule ℚ (Q ⟶ (chains X).X n))
    (h : ∀ z : simplices X _⦋n⦌, gen z ∈ S)
    (w : Q ⟶ (chains X).X n) : w ∈ S := by
  let e : (chains X).X n →ₗ[ℚ] (Q ⟶ (chains X).X n) :=
    { toFun := fun x => ModuleCat.ofHom ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight x)
      map_add' := fun x y => by
        apply ModuleCat.hom_ext
        exact LinearMap.ext fun t => smul_add t x y
      map_smul' := fun c x => by
        apply ModuleCat.hom_ext
        exact LinearMap.ext fun t => smul_comm t c x }
  let T := S.comap e
  have ev (f : Q ⟶ (chains X).X n) (t : ℚ) : e (f t) = t • f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change r • f.hom t = t • f.hom r
    rw [← map_smul, ← map_smul, smul_eq_mul,smul_eq_mul,mul_comm]
  have hv : ModuleCat.ofHom T.mkQ = 0 := by
    apply gen_ext (X := X) (n := n)
    intro z
    rw [Limits.comp_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    apply (Submodule.Quotient.mk_eq_zero T).mpr
    change e (gen z t) ∈ S
    rw [ev]
    exact S.smul_mem _ (h z)
  have hw : e (w (1 : ℚ)) ∈ S :=
    (Submodule.Quotient.mk_eq_zero T).mp (ConcreteCategory.congr_hom hv (w (1 : ℚ)))
  rwa [ev,one_smul] at hw

theorem fine_mono {Y : Type} [MetricSpace Y] {a b : ℝ} (h : a ≤ b) :
    fine Y n a ≤ fine Y n b := by
  apply Submodule.span_mono
  rintro _ ⟨z,rfl,hz⟩
  exact ⟨z,rfl,fun x y => (hz x y).trans_le h⟩

def good (S : Submodule ℚ (Q ⟶ (chains X).X n)) :
    Submodule ℚ (Q ⟶ (chains X).X n) where
  carrier := {w | ∃ δ > 0, ∀ u ∈ fine (Delta n) n δ, w ≫ extend u X ∈ S}
  zero_mem' := ⟨1,one_pos,fun _ _ => by rw [Limits.zero_comp]; exact S.zero_mem⟩
  add_mem' := by
    rintro a b ⟨ε,he,ha⟩ ⟨δ,hd,hb⟩
    refine ⟨min ε δ,lt_min he hd,fun u hu => ?_⟩
    rw [Preadditive.add_comp]
    exact S.add_mem (ha u (fine_mono (min_le_left _ _) hu))
      (hb u (fine_mono (min_le_right _ _) hu))
  smul_mem' := by
    rintro c a ⟨ε,he,ha⟩
    refine ⟨ε,he,fun u hu => ?_⟩
    rw [Linear.smul_comp]
    exact S.smul_mem _ (ha u hu)

theorem transfer (S : Submodule ℚ (Q ⟶ (chains X).X n))
    (loc : ∀ z : simplices X _⦋n⦌, ∃ δ > 0, ∀ y : simplices (simplex n) _⦋n⦌,
      (∀ u v, dist (Cuts.value y u) (Cuts.value y v) < δ) →
      gen (post (realize z) y) ∈ S)
    (w : Q ⟶ (chains X).X n) :
    ∃ δ > 0, ∀ u ∈ fine (Delta n) n δ, w ≫ extend u X ∈ S := by
  apply gen_span (good S) _ w
  intro z
  obtain ⟨δ,hd,h⟩ := loc z
  refine ⟨δ,hd,?_⟩
  intro u hu
  rw [gen_extend]
  unfold fine at hu
  induction hu using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨y,rfl,hy⟩ := ha
    erw [gen_map]
    exact h y hy
  | zero => rw [Limits.zero_comp]; exact S.zero_mem
  | add a b _ _ ha hb => rw [Preadditive.add_comp]; exact S.add_mem ha hb
  | smul c a _ ha => rw [Linear.smul_comp]; exact S.smul_mem _ ha

end CapHomology.Mesh.Radial
