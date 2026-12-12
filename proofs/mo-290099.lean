import OMAStatements.S_mo_290099
import Mathlib

-- Problem: mo-290099
-- Upstream: https://mathoverflow.net/questions/290099
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section
open Filter Topology


namespace OMA.Aux_mo_290099

open OMA.S_mo_290099

variable {d : ℕ} {o : Point d} {ε : ℝ} {x : ℕ → Point d}

theorem mem_seen {b : Index d} {n : ℕ} :
    b ∈ seen o ε x n ↔ ∃ k < n, box o ε (x k) = b := by
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, hb⟩
    exact ⟨k, hk, hb⟩
  · rintro ⟨k, hk, hb⟩
    exact ⟨x k, ⟨k, hk, rfl⟩, hb⟩

theorem seen_mono : Monotone (seen o ε x) := by
  intro n m h b hb
  obtain ⟨k, hk, rfl⟩ := mem_seen.mp hb
  exact mem_seen.mpr ⟨k, hk.trans_le h, rfl⟩

theorem finite_seen (n : ℕ) : (seen o ε x n).Finite :=
  ((Set.finite_Iio n).image x).image (box o ε)

theorem finite_boxes (hε : 0 < ε) {A : Set (Point d)} {l u : Point d}
    (hA : A ⊆ Set.Icc l u) : (box o ε '' A).Finite := by
  apply (Set.Finite.pi' (fun i => Set.finite_Icc (box o ε l i) (box o ε u i))).subset
  rintro _ ⟨y, hy, rfl⟩ i
  obtain ⟨hl, hu⟩ := hA hy
  exact ⟨Int.floor_mono ((div_le_div_iff_of_pos_right hε).2 (sub_le_sub_right (hl i) _)),
    Int.floor_mono ((div_le_div_iff_of_pos_right hε).2 (sub_le_sub_right (hu i) _))⟩

theorem stabilize (hR : (Set.range (box o ε ∘ x)).Finite) :
    ∀ᶠ n in atTop, seen o ε x n = Set.range (box o ε ∘ x) := by
  have hall : ∀ᶠ n in atTop, ∀ b ∈ Set.range (box o ε ∘ x), b ∈ seen o ε x n := by
    apply (eventually_all_finite hR).2
    rintro b ⟨k, rfl⟩
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    exact mem_seen.mpr ⟨k, hn, rfl⟩
  filter_upwards [hall] with n hn
  apply Set.Subset.antisymm _ hn
  intro b hb
  obtain ⟨k, _, rfl⟩ := mem_seen.mp hb
  exact ⟨k, rfl⟩

theorem late_box (f : Point d → Point d) (a p : Point d) (b : Index d)
    (hf : Continuous f) (hp : f p = p)
    (hcl : p ∈ closure (Set.range fun k : ℕ => f^[k] a))
    (hbox : p ∉ closure {y | box o ε y = b})
    (hvisit : ∀ s : ℕ, ∃ k : ℕ, box o ε (f^[k + s] a) = b) (n : ℕ) :
    ∃ s : ℕ, ∃ m > n,
      count o ε (fun k : ℕ => f^[k + s] a) n <
        count o ε (fun k : ℕ => f^[k + s] a) m := by
  let C : Set (Point d) := {y | box o ε y = b}
  have hnear : (closure C)ᶜ ∈ 𝓝 p := isClosed_closure.isOpen_compl.mem_nhds hbox
  have havoid : ∀ᶠ y in 𝓝 p, ∀ k ∈ Set.Iio n, f^[k] y ∈ (closure C)ᶜ := by
    apply (eventually_all_finite (Set.finite_Iio n)).2
    intro k _
    have hfix : f^[k] p = p := (show Function.IsFixedPt f p from hp).iterate k
    have ht : Tendsto f^[k] (𝓝 p) (𝓝 p) := by
      simpa only [hfix] using (hf.iterate k).continuousAt.tendsto (x := p)
    exact ht.eventually hnear
  obtain ⟨_, hy, ⟨s, rfl⟩⟩ := mem_closure_iff_nhds.mp hcl _ havoid
  let z : ℕ → Point d := fun k => f^[k + s] a
  have hb : b ∉ seen o ε z n := by
    intro h
    obtain ⟨k, hk, heq⟩ := mem_seen.mp h
    have hk' := hy k hk
    rw [← Function.iterate_add_apply] at hk'
    exact hk' (subset_closure heq)
  obtain ⟨k, hk⟩ := hvisit s
  refine ⟨s, max n k + 1, by omega, ?_⟩
  have hnew : b ∈ seen o ε z (max n k + 1) :=
    mem_seen.mpr ⟨k, by omega, hk⟩
  exact Set.ncard_lt_ncard
    (Set.ssubset_iff_subset_ne.mpr
      ⟨seen_mono (by omega), fun heq => hb (heq ▸ hnew)⟩)
    (finite_seen _)

end OMA.Aux_mo_290099

theorem OMA.solution : type_of% @OMA.S_mo_290099.main := by
  open OMA.S_mo_290099 OMA.Aux_mo_290099 in
  intro d o ε hε
  refine ⟨?_, ?_, ?_⟩
  · intro y b
    rw [funext_iff]
    apply forall_congr'
    intro i
    change ⌊(y i - o i) / ε⌋ = b i ↔ _
    rw [Int.floor_eq_iff, le_div_iff₀ hε, div_lt_iff₀ hε]
    constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith
  · intro A l u hA x hx
    dsimp only
    let B := box o ε '' A
    let R := Set.range (box o ε ∘ x)
    have hB : B.Finite := finite_boxes hε hA
    have hRB : R ⊆ B := by
      rintro _ ⟨k, rfl⟩
      exact ⟨x k, hx ⟨k, rfl⟩, rfl⟩
    have hR : R.Finite := hB.subset hRB
    have hs : ∀ᶠ n in atTop, seen o ε x n = R ∧ count o ε x n = R.ncard := by
      filter_upwards [stabilize hR] with n hn
      exact ⟨hn, congrArg Set.ncard hn⟩
    refine ⟨hB, hR, ?_, hs, ?_, ?_⟩
    · intro n m h
      exact Set.ncard_le_ncard (seen_mono h) (finite_seen m)
    · intro w
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hs] with n hn
      simp [hn.2, R]
    · intro r hr hr0
      have hcover : R = B ↔ ∀ y ∈ A, ∃ k, box o ε (x k) = box o ε y := by
        constructor
        · intro heq y hy
          have hb : box o ε y ∈ B := ⟨y, hy, rfl⟩
          rw [← heq] at hb
          exact hb
        · intro h
          apply Set.Subset.antisymm hRB
          rintro _ ⟨y, hy, rfl⟩
          exact h y hy
      rw [← hcover]
      constructor
      · intro h
        have hlt : ∀ᶠ n in atTop, r n < 1 := (tendsto_order.mp hr).2 _ zero_lt_one
        obtain ⟨n, hn, hnr, hnlt⟩ := (hs.and (h.and hlt)).exists
        rw [hn.2] at hnr
        apply Set.eq_of_subset_of_ncard_le hRB _ hB
        by_contra! hcard
        have hcast : (R.ncard : ℝ) + 1 ≤ B.ncard := by exact_mod_cast hcard
        linarith
      · intro heq
        filter_upwards [hs] with n hn
        rw [hn.2, heq, sub_self]
        exact hr0 n
  · exact late_box
