import OMAStatements.S_mo_458240
open OMA.S_mo_458240 Set Topology ContinuousMap
open scoped unitInterval

namespace OMA.X_mo_458240

theorem contractible (X : Type*) [TopologicalSpace X] [ContractibleSpace X]
    (n : ℕ) : ContractibleSpace (Quotient (permutationSetoid X n)) := by
  let Q := Quotient (permutationSetoid X n)
  let q : (Fin n → X) → Q := @Quotient.mk' _ (permutationSetoid X n)
  have hq : IsOpenQuotientMap q := by
    refine ⟨(isQuotientMap_quotient_mk' (s := permutationSetoid X n)).surjective,
      continuous_quotient_mk', ?_⟩
    intro U hU
    apply (isQuotientMap_quotient_mk' (s := permutationSetoid X n)).isOpen_preimage.mp
    have hpre : q ⁻¹' (q '' U) =
        Set.iUnion (fun perm : Equiv.Perm (Fin n) => (fun x : Fin n → X => x ∘ perm) ⁻¹' U) := by
      ext x
      simp only [mem_preimage, mem_image, mem_iUnion]
      constructor
      · rintro ⟨y, hy, he⟩
        obtain ⟨perm, hperm⟩ := Quotient.exact he
        have hye : y = x ∘ perm := funext hperm
        exact ⟨perm, hye ▸ hy⟩
      · rintro ⟨perm, h⟩
        exact ⟨x ∘ perm, h, Quotient.sound ⟨perm, fun _ => rfl⟩⟩
    change IsOpen (q ⁻¹' (q '' U))
    rw [hpre]
    exact isOpen_iUnion fun perm => hU.preimage (continuous_pi fun i => continuous_apply (perm i))
  obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic X
  let F (t : I) : Q → Q :=
    Quotient.lift (fun x => q (fun i => H (t,x i))) (by
      rintro x y ⟨perm,hperm⟩
      exact Quotient.sound ⟨perm, fun i => congrArg (fun z => H (t,z)) (hperm i)⟩)
  have hc : Continuous (fun z : I × Q => F z.1 z.2) := by
    apply (IsOpenQuotientMap.id.prodMap hq).isQuotientMap.continuous_iff.mpr
    change Continuous (fun z : I × (Fin n → X) => q (fun i => H (z.1,z.2 i)))
    exact hq.continuous.comp (continuous_pi fun i =>
      (map_continuous H).comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))
  apply (contractible_iff_id_nullhomotopic Q).mpr
  refine ⟨q (fun _ => x₀), ⟨⟨⟨fun z => F z.1 z.2,hc⟩,?_,?_⟩⟩⟩
  · intro x
    refine Quotient.inductionOn' x fun a => ?_
    change q (fun i => H (0,a i)) = q a
    congr 1
    exact funext fun i => H.map_zero_left (a i)
  · intro x
    refine Quotient.inductionOn' x fun a => ?_
    change q (fun i => H (1,a i)) = q (fun _ => x₀)
    congr 1
    exact funext fun i => H.map_one_left (a i)

end OMA.X_mo_458240

theorem OMA.solution : type_of% @OMA.S_mo_458240.main := by
  intro n _
  refine ⟨fun X _ _ => OMA.X_mo_458240.contractible X n,?_⟩
  intro x
  letI := OMA.X_mo_458240.contractible (ℝ × ℝ) n
  infer_instance
