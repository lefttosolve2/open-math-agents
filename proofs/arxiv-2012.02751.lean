import OMAStatements.S_arxiv_2012_02751
import Mathlib

open Filter
open scoped Topology
open OMA.S_arxiv_2012_02751

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02751.main := by
  intro X _ _ hP A hA z hz
  by_contra hzn
  let V : Set X := (closure (seqClosure A \ A))ᶜ
  have hV_open : IsOpen V := isClosed_closure.isOpen_compl
  have hzV : z ∈ V := hzn
  let S : Set X := A ∪ Vᶜ
  have hzS : z ∉ S := by
    rintro (hzA | hzVc)
    · exact hz.2 hzA
    · exact hzVc hzV
  have hS_not_closed : ¬ IsClosed S := by
    intro hS
    have hcl : closure A ⊆ S := by
      calc closure A ⊆ closure S := closure_mono Set.subset_union_left
        _ = S := hS.closure_eq
    exact hzS (hcl hz.1)
  have hS_not_rad : ¬ RadiallyClosed S := fun h => hS_not_closed (hP S h)
  simp only [RadiallyClosed, not_forall] at hS_not_rad
  rcases hS_not_rad with ⟨κ, _, hne, f, x, hfS, hfx, hxS⟩
  have hxA : x ∉ A := fun hxA => hxS (Or.inl hxA)
  have hxV : x ∈ V := by
    by_contra hxVc
    exact hxS (Or.inr hxVc)
  have hev : ∀ᶠ i in atTop, f i ∈ A := by
    have hV_mem : V ∈ 𝓝 x := hV_open.mem_nhds hxV
    filter_upwards [hfx hV_mem] with i hiV
    rcases hfS i with hiA | hiVc
    · exact hiA
    · exact absurd hiV hiVc
  rw [eventually_atTop] at hev
  rcases hev with ⟨i₀, hi₀⟩
  let α := κ.ord.ToType
  have : Nonempty α := hne
  by_cases hcof : ∃ C : Set α, C.Countable ∧ ∀ a : α, ∃ c ∈ C, a ≤ c
  · rcases hcof with ⟨C, hC_count, hC_cof⟩
    have hC_ne : C.Nonempty := by
      obtain ⟨a⟩ := hne
      obtain ⟨c, hc, _⟩ := hC_cof a
      exact ⟨c, hc⟩
    by_cases hC_max : ∃ m ∈ C, ∀ c ∈ C, c ≤ m
    · rcases hC_max with ⟨m, _, hm⟩
      have hm_top : ∀ a : α, a ≤ m := fun a => by
        obtain ⟨c, hc, hac⟩ := hC_cof a
        exact hac.trans (hm c hc)
      have hxm : x = f m := by
        by_contra hne_xm
        have hopen : IsOpen ({f m}ᶜ : Set X) := isClosed_singleton.isOpen_compl
        have hmem : ({f m}ᶜ : Set X) ∈ 𝓝 x := hopen.mem_nhds hne_xm
        obtain ⟨k, hk⟩ := eventually_atTop.mp (hfx hmem)
        exact hk m (hm_top k) rfl
      exact hxS (hxm ▸ hfS m)
    · push Not at hC_max
      have : Countable C := hC_count.to_subtype
      have : Nonempty C := hC_ne.to_subtype
      obtain ⟨e, he⟩ := exists_surjective_nat C
      obtain ⟨c₀, hc₀C, hc₀⟩ := hC_cof i₀
      have hstep : ∀ y : C, ∃ z : C, y.1 < z.1 := by
        intro y
        obtain ⟨z, hzC, hyz⟩ := hC_max y.1 y.2
        exact ⟨⟨z, hzC⟩, hyz⟩
      let u : ℕ → C := Nat.rec ⟨c₀, hc₀C⟩ fun n un =>
        Classical.choose (hstep (if un.1 ≤ (e n).1 then e n else un))
      have hu_lt : ∀ n, (u n).1 < (u (n + 1)).1 ∧ (e n).1 < (u (n + 1)).1 := by
        intro n
        have hspec : (if (u n).1 ≤ (e n).1 then e n else u n).1 < (u (n + 1)).1 :=
          Classical.choose_spec (hstep (if (u n).1 ≤ (e n).1 then e n else u n))
        split_ifs at hspec with hle
        · exact ⟨lt_of_le_of_lt hle hspec, hspec⟩
        · exact ⟨hspec, lt_trans (lt_of_not_ge hle) hspec⟩
      have hu_mono : StrictMono (fun n => (u n).1) :=
        strictMono_nat_of_lt_succ fun n => (hu_lt n).1
      have hu_ge : ∀ n, i₀ ≤ (u n).1 := fun n =>
        hc₀.trans (hu_mono.monotone (Nat.zero_le n))
      have hu_tendsto : Tendsto (fun n => (u n).1) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro a
        obtain ⟨c, hcC, hac⟩ := hC_cof a
        obtain ⟨n, hn⟩ := he ⟨c, hcC⟩
        refine ⟨n + 1, fun m hm => ?_⟩
        have h1 : a ≤ (e n).1 := by simpa [hn] using hac
        have h2 : (e n).1 < (u (n + 1)).1 := (hu_lt n).2
        have h3 : (u (n + 1)).1 ≤ (u m).1 := hu_mono.monotone hm
        exact h1.trans (h2.le.trans h3)
      have hseq : x ∈ seqClosure A := by
        refine ⟨fun n => f (u n).1, fun n => hi₀ _ (hu_ge n), hfx.comp hu_tendsto⟩
      exact hxV (subset_closure ⟨hseq, hxA⟩)
  · push Not at hcof
    have hex_cof : ∃ a ∈ A, ∀ k : α, ∃ i ≥ k, i₀ ≤ i ∧ f i = a := by
      by_contra hno
      push Not at hno
      have hb : ∀ a : A, ∃ b : α, ∀ i, i₀ ≤ i → f i = a.1 → i < b := by
        intro a
        obtain ⟨k, hk⟩ := hno a.1 a.2
        exact ⟨k, fun i hi₀i hfi => lt_of_not_ge fun hik => hk i hik hi₀i hfi⟩
      choose b hb using hb
      have : Countable A := hA.to_subtype
      let B : Set α := insert i₀ (Set.range b)
      have hB_count : B.Countable := (Set.countable_range b).insert i₀
      obtain ⟨j, hj⟩ := hcof B hB_count
      have hi₀j : i₀ ≤ j := (hj i₀ (Or.inl rfl)).le
      have hfjA : f j ∈ A := hi₀ j hi₀j
      have hjb : j < b ⟨f j, hfjA⟩ := hb ⟨f j, hfjA⟩ j hi₀j rfl
      have hbj : b ⟨f j, hfjA⟩ < j := hj _ (Or.inr ⟨⟨f j, hfjA⟩, rfl⟩)
      exact lt_asymm hjb hbj
    rcases hex_cof with ⟨a, haA, ha_cof⟩
    have hxa : x = a := by
      by_contra hne_xa
      have hopen : IsOpen ({a}ᶜ : Set X) := isClosed_singleton.isOpen_compl
      have hmem : ({a}ᶜ : Set X) ∈ 𝓝 x := hopen.mem_nhds hne_xa
      obtain ⟨k, hk⟩ := eventually_atTop.mp (hfx hmem)
      obtain ⟨i, hik, _, hfi⟩ := ha_cof k
      exact hk i hik hfi
    exact hxA (hxa ▸ haA)
