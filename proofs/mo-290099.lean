-- Upstream: statements/mo-290099.lean (declaration OMA.S_mo_290099.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_290099
import Mathlib

open OMA.S_mo_290099 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_290099.main := by
  intro d o ε hε
  refine ⟨fun y b => ?_, ?_, ?_⟩
  · constructor
    · rintro rfl i
      have h1 := Int.floor_le ((y i - o i) / ε)
      have h2 := Int.lt_floor_add_one ((y i - o i) / ε)
      rw [le_div_iff₀ hε] at h1
      rw [div_lt_iff₀ hε] at h2
      simp only [box]
      constructor <;> linarith
    · intro h
      funext i
      simp only [box]
      rw [Int.floor_eq_iff, le_div_iff₀ hε, div_lt_iff₀ hε]
      constructor <;> linarith [h i]
  · intro A l u hA x hx B R
    have hmono : Monotone (box o ε) := fun a c h i =>
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith [h i]) hε.le)
    have hBf : B.Finite := (Set.finite_Icc (box o ε l) (box o ε u)).subset (by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨hmono (hA hy).1, hmono (hA hy).2⟩)
    have hRB : R ⊆ B := by
      rintro _ ⟨k, rfl⟩
      exact ⟨x k, hx ⟨k, rfl⟩, rfl⟩
    have hRf : R.Finite := hBf.subset hRB
    have hseenR : ∀ n, seen o ε x n ⊆ R := by
      rintro n _ ⟨_, ⟨k, -, rfl⟩, rfl⟩
      exact ⟨k, rfl⟩
    have hseenf : ∀ n, (seen o ε x n).Finite := fun n => hRf.subset (hseenR n)
    have hsm : Monotone (seen o ε x) := fun m n h =>
      Set.image_mono (Set.image_mono (Set.Iio_subset_Iio h))
    have hmon : Monotone (count o ε x) := fun m n h =>
      Set.ncard_le_ncard (hsm h) (hseenf n)
    obtain ⟨N, hN⟩ : ∃ N, R ⊆ seen o ε x N := by
      have : ∀ r ∈ R, ∃ N, r ∈ seen o ε x N := by
        rintro _ ⟨k, rfl⟩
        exact ⟨k + 1, x k, ⟨k, Nat.lt_succ_self k, rfl⟩, rfl⟩
      choose! g hg using this
      obtain ⟨N, hN⟩ := (hRf.image g).bddAbove
      exact ⟨N, fun r hr => hsm (hN ⟨r, hr, rfl⟩) (hg r hr)⟩
    have hev : ∀ n, N ≤ n → seen o ε x n = R := fun n hn =>
      subset_antisymm (hseenR n) (hN.trans (hsm hn))
    have hc : ∀ n, N ≤ n → count o ε x n = R.ncard := fun n hn => by
      simp only [count, hev n hn]
    refine ⟨hBf, hRf, hmon, eventually_atTop.2 ⟨N, fun n hn => ⟨hev n hn, hc n hn⟩⟩,
      fun w => ?_, fun r hr hr0 => ⟨fun h y hy => ?_, fun h => ?_⟩⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [hc n hn, sub_self, mul_zero]
    · by_contra hne
      push_neg at hne
      have hlt : R.ncard < B.ncard := Set.ncard_lt_ncard
        ((Set.ssubset_iff_of_subset hRB).2 ⟨box o ε y, ⟨y, hy, rfl⟩, by
          rintro ⟨k, hk⟩
          exact hne k hk⟩) hBf
      have h1 : ∀ᶠ n in atTop, r n < 1 := hr.eventually (gt_mem_nhds one_pos)
      obtain ⟨n, hn1, hn2, hn3⟩ := (h.and (h1.and (eventually_ge_atTop N))).exists
      rw [hc n hn3] at hn1
      have : (R.ncard : ℝ) + 1 ≤ B.ncard := by exact_mod_cast hlt
      linarith
    · have hBR : B = R := subset_antisymm (by
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨k, hk⟩ := h y hy
        exact ⟨k, hk⟩) hRB
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [hc n hn, hBR, sub_self]
      exact hr0 n
  · intro f a p b hf hp x hpc hpb hinf n
    have hopen : IsOpen (closure {y | box o ε y = b})ᶜ := isClosed_closure.isOpen_compl
    have hV : ∀ᶠ z in 𝓝 p, ∀ j ∈ Finset.range n, f^[j] z ∈ (closure {y | box o ε y = b})ᶜ :=
      (eventually_all_finset (Finset.range n)).2 fun j _ =>
        (hf.iterate j).continuousAt.preimage_mem_nhds
          (hopen.mem_nhds (by rw [Function.iterate_fixed hp j]; exact hpb))
    obtain ⟨_, hzV, s, rfl⟩ := mem_closure_iff_nhds.1 hpc _ hV
    have hzV' : ∀ j ∈ Finset.range n, f^[j] (x s) ∉ closure {y | box o ε y = b} := hzV
    obtain ⟨k, hk⟩ := hinf s
    have hkn : n ≤ k := by
      by_contra hlt
      push_neg at hlt
      exact hzV' k (Finset.mem_range.2 hlt) (subset_closure
        (show box o ε (f^[k] (f^[s] a)) = b by rw [← Function.iterate_add_apply]; exact hk))
    refine ⟨s, k + 1, by omega, ?_⟩
    unfold count seen
    refine Set.ncard_lt_ncard ?_ (((Set.finite_Iio _).image _).image _)
    refine (Set.ssubset_iff_of_subset (Set.image_mono (Set.image_mono
      (Set.Iio_subset_Iio (by omega))))).2 ⟨b, ⟨_, ⟨k, Nat.lt_succ_self k, rfl⟩, hk⟩, ?_⟩
    rintro ⟨_, ⟨j, hj, rfl⟩, hjb⟩
    exact hzV' j (Finset.mem_range.2 hj) (subset_closure
      (show box o ε (f^[j] (f^[s] a)) = b by rw [← Function.iterate_add_apply]; exact hjb))
