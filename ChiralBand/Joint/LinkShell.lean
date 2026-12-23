-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapGlued

@[expose] public section

/-! A clopen subset of the cubic shell projects to a clopen subset
of the cylinder. A singleton fibre prevents a disconnection. -/
noncomputable section
namespace Chiral.Links
open Topology FreePlug LensTower Set
open scoped unitInterval

def forgetRoot (z : Shell) : S3 × I := (z.val.1,z.val.2.1)

theorem root_cont : Continuous forgetRoot := by unfold forgetRoot; fun_prop

theorem root_onto : Function.Surjective forgetRoot := by
  rintro ⟨x,t⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (rhs x t) (by decide : 0 < 3)
  exact ⟨⟨(x,t,z),hz⟩,rfl⟩

def turnRoot (h : H) (z : Shell) : Shell :=
  ⟨(z.val.1,z.val.2.1,root h * z.val.2.2),by
    change (root h * z.val.2.2)^3 = rhs z.val.1 z.val.2.1
    rw [mul_pow,root_cube,one_mul,z.prop]⟩

theorem root_open : IsOpenMap forgetRoot := by
  intro U hU
  have q := root_cont.isClosedMap.isQuotientMap root_cont root_onto
  apply q.isCoinducing.isOpen_preimage.mp
  have e : forgetRoot ⁻¹' (forgetRoot '' U) = ⋃ h : H, turnRoot h ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨w,hw,eq⟩
      have l : w.val.1 = z.val.1 := congrArg (fun x : S3 × I => x.1) eq
      have t : w.val.2.1 = z.val.2.1 := congrArg (fun x : S3 × I => x.2) eq
      have hz : w.val.2.2 ^ 3 = z.val.2.2 ^ 3 := by rw [w.prop,z.prop,l,t]
      obtain ⟨h,hh⟩ := cube_ratio _ _ hz
      have he : turnRoot h z = w := Subtype.ext (Prod.ext l.symm (Prod.ext t.symm hh.symm))
      exact mem_iUnion.mpr ⟨h,show turnRoot h z ∈ U by rw [he]; exact hw⟩
    · intro hz
      obtain ⟨h,hh⟩ := mem_iUnion.mp hz
      exact ⟨turnRoot h z,hh,rfl⟩
  rw [e]
  exact isOpen_iUnion fun h => hU.preimage (by unfold turnRoot; fun_prop)

theorem shell_connected : ConnectedSpace Shell := by
  let x : S3 := ⟨!₂[(1 : ℂ),0], (Puncture.sphere_iff _).mpr (by
    change ‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1
    norm_num)⟩
  let z : Shell := ⟨(x,1,0),by
    change (0:ℂ)^3 = rhs x 1
    simp [rhs,x]⟩
  have unique (w : Shell) (e : forgetRoot w = forgetRoot z) : w = z := by
    have l : w.val.1 = x := congrArg Prod.fst e
    have t : w.val.2.1 = 1 := congrArg Prod.snd e
    have c := w.prop
    change w.val.2.2^3 = rhs w.val.1 w.val.2.1 at c
    simp [l,t,rhs,x] at c
    exact Subtype.ext (Prod.ext l (Prod.ext t c))
  have hit (U : Set Shell) (h : IsClopen U) (hn : U.Nonempty) : z ∈ U := by
    have hc : IsClopen (forgetRoot '' U) := ⟨root_cont.isClosedMap _ h.1,root_open _ h.2⟩
    have hz : forgetRoot z ∈ forgetRoot '' U := hc.eq_univ (hn.image _) ▸ mem_univ _
    obtain ⟨w,hw,e⟩ := hz
    exact unique w e ▸ hw
  refine connectedSpace_iff_clopen.mpr ⟨⟨z⟩,?_⟩
  intro U h
  rcases U.eq_empty_or_nonempty with he|hn
  · exact .inl he
  refine .inr (eq_univ_of_forall fun w => ?_)
  by_contra hw
  exact hit Uᶜ h.compl ⟨w,hw⟩ (hit U h hn)

end Chiral.Links
