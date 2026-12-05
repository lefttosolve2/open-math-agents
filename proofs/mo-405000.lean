import OMAStatements.S_mo_405000
import Mathlib

/-!
Each part is checked directly. Antitone chains of atoms are constant, and decreasing chains of
nonempty subsets of Bool have nonempty intersection. The stage maps are preimages under surjective
prefix maps. The last part fails because the singleton of the all-true sequence must be sent to the
empty set, as must the empty set, contradicting injectivity.
-/

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_405000.main := by
  have hAt : ∀ (X : Type) (s : Set X), OMA.S_mo_405000.ClosedInf (OMA.S_mo_405000.Atoms s) := by
    intro X s
    have hsing : ∀ p q : OMA.S_mo_405000.Atoms s, p ≤ q → p = q := by
      intro p q h
      obtain ⟨x, -, hx⟩ := p.2
      obtain ⟨y, -, hy⟩ := q.2
      have hxp : x ∈ p.1 := by rw [hx]; exact mem_singleton x
      have hxq : x ∈ q.1 := h hxp
      rw [hy] at hxq
      have : x = y := hxq
      exact Subtype.ext (by rw [hx, hy, this])
    intro f hf
    refine ⟨f 0, ?_, fun b hb => hb ⟨0, rfl⟩⟩
    rintro _ ⟨k, rfl⟩
    exact (hsing _ _ (hf (Nat.zero_le k))).ge
  have h1 : OMA.S_mo_405000.ClosedInf OMA.S_mo_405000.P := by
    intro f hf
    have hne : (⋂ n, (f n).1).Nonempty := by
      by_cases h : ∀ n, true ∈ (f n).1
      · exact ⟨true, mem_iInter.mpr h⟩
      · rw [not_forall] at h
        obtain ⟨N, hN⟩ := h
        have hfa : ∀ n, false ∈ (f n).1 := by
          intro n
          obtain ⟨b, hb⟩ := (f (max n N)).2
          have hbN : b ∈ (f N).1 := hf (le_max_right n N) hb
          cases b with
          | false => exact hf (le_max_left n N) hb
          | true => exact absurd hbN hN
        exact ⟨false, mem_iInter.mpr hfa⟩
    refine ⟨⟨⋂ n, (f n).1, hne⟩, ?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact iInter_subset (fun n => (f n).1) k
    · intro b hb
      exact subset_iInter fun n => hb ⟨n, rfl⟩
  have h4 : ∀ n, Function.Injective (OMA.S_mo_405000.stage n) := by
    intro n
    have hsurj : Function.Surjective (OMA.S_mo_405000.pref n) := by
      intro a
      refine ⟨⟨fun i => if h : i < n then a ⟨i, h⟩ else false,
        ⟨n, fun m hm => dif_neg (not_lt.mpr hm)⟩⟩, ?_⟩
      funext i
      simp [OMA.S_mo_405000.pref]
    rw [CompleteLatticeHom.coe_setPreimage]
    exact Set.preimage_injective.mpr hsurj
  refine ⟨h1, hAt _ _, fun I p => ⟨fun i => (p i).2.some, fun i => (p i).2.some_mem⟩, h4, ?_, ?_, ?_⟩
  · intro m n h s
    ext x
    exact Iff.rfl
  · intro n a c
    exact ⟨hAt _ _, fun t ⟨x, hx⟩ htc => ⟨⟨{x}, x, htc hx, rfl⟩, singleton_subset_iff.mpr hx⟩⟩
  · rintro ⟨F, hF, hcyl⟩
    have hx0 : F {fun _ => true} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨N, hN⟩ := y.2
      have hsub : ({fun _ => true} : Set (ℕ → Bool)) ⊆
          (fun (x : ℕ → Bool) (i : Fin (N + 1)) => x i) ⁻¹' {fun _ => true} := by
        rintro _ rfl
        rfl
      have hmem := OrderHomClass.mono F hsub hy
      rw [hcyl] at hmem
      have hp : OMA.S_mo_405000.pref (N + 1) y = fun _ => true := hmem
      have h1 : y.1 N = true := congrFun hp ⟨N, Nat.lt_succ_self N⟩
      rw [hN N le_rfl] at h1
      exact Bool.false_ne_true h1
    have hbot : F ∅ = ∅ := map_bot F
    exact Set.singleton_ne_empty _ (hF (hx0.trans hbot.symm))
