import OMAStatements.S_mo_53436

/-! A positive density of fixed ranks preserves the order of growth of distinct paired sums in Igor Rivin’s MathOverflow 53436. -/
namespace OMA.S_mo_53436
open Filter
open scoped Topology

theorem scaleBounds (A B : ℝ → ℕ) (α : ℝ)
    (hA : Tendsto (fun L => (A L : ℝ) / L ^ α) atTop (𝓝 1))
    (hB : Tendsto (fun L => (B L : ℝ) / L ^ α) atTop (𝓝 1)) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ L : ℝ in atTop, 0 < L ∧
      k * L ^ α ≤ (min (A (L/2)) (B (L/2)) : ℕ) ∧ (A L : ℝ) ≤ 2 * L ^ α := by
  have hs : Tendsto (fun L : ℝ => L / 2) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) tendsto_id
  have lowA : ∀ᶠ L : ℝ in atTop, 1/2 < (A (L/2) : ℝ) / (L/2) ^ α :=
    (hA.comp hs).eventually_const_lt (by norm_num : (1/2 : ℝ) < 1)
  have lowB : ∀ᶠ L : ℝ in atTop, 1/2 < (B (L/2) : ℝ) / (L/2) ^ α :=
    (hB.comp hs).eventually_const_lt (by norm_num : (1/2 : ℝ) < 1)
  have upA : ∀ᶠ L : ℝ in atTop, (A L : ℝ) / L ^ α < 2 :=
    hA.eventually_lt_const (by norm_num : (1 : ℝ) < 2)
  refine ⟨(1/2 : ℝ) / (2:ℝ)^α, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), lowA, lowB, upA] with L hL ha hb hu
  have hp : 0 < (L / 2) ^ α := Real.rpow_pos_of_pos (by positivity) _
  have he : ((1/2 : ℝ) / (2:ℝ)^α) * L ^ α = (1/2 : ℝ) * (L/2) ^ α := by
    rw [Real.div_rpow hL.le (by norm_num : (0 : ℝ) ≤ 2) α]
    ring
  refine ⟨hL, ?_, ((div_lt_iff₀ (Real.rpow_pos_of_pos hL α)).mp hu).le⟩
  rw [he, Nat.cast_min]
  exact le_min ((lt_div_iff₀ hp).mp ha).le ((lt_div_iff₀ hp).mp hb).le

theorem countBounds (a b : ℕ → ℝ) (σ : Equiv.Perm ℕ) (A B : ℝ → ℕ)
    (ha : StrictMono a) (hb : StrictMono b)
    (ca : ∀ L i, a i < L ↔ i < A L) (cb : ∀ L i, b i < L ↔ i < B L)
    (L : ℝ) (hL : 0 < L) :
    (hits σ (min (A (L/2)) (B (L/2)))).card ≤ sumCount a b σ A L ∧
    sumCount a b σ A L ≤ A L := by
  classical
  let H := hits σ (min (A (L/2)) (B (L/2)))
  let T := (Finset.range (A L)).filter (fun i => a i + b (σ i) < L)
  let F := fun i : ℕ => a i + b i
  let G := fun i : ℕ => a i + b (σ i)
  have hmono : StrictMono F := by
    intro i j hij
    exact add_lt_add (ha hij) (hb hij)
  have hsub : H.image F ⊆ T.image G := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' : i < min (A (L/2)) (B (L/2)) ∧ σ i = i := by
      simpa [H, hits] using hi
    have hai := (ca (L/2) i).2 (lt_of_lt_of_le hi'.1 (min_le_left _ _))
    have hbi := (cb (L/2) i).2 (lt_of_lt_of_le hi'.1 (min_le_right _ _))
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((ca L i).1 (by linarith)), ?_⟩, ?_⟩
    · rw [hi'.2]
      linarith
    · simp [F, G, hi'.2]
  change H.card ≤ (T.image G).card ∧ (T.image G).card ≤ A L
  constructor
  · calc H.card = (H.image F).card := (Finset.card_image_of_injective H hmono.injective).symm
         _ ≤ (T.image G).card := Finset.card_le_card hsub
  · calc (T.image G).card ≤ T.card := Finset.card_image_le
         _ ≤ (Finset.range (A L)).card := Finset.card_le_card (Finset.filter_subset _ _)
         _ = A L := Finset.card_range _

end OMA.S_mo_53436

open OMA.S_mo_53436 Filter

theorem OMA.solution : type_of% @OMA.S_mo_53436.main := by
  intro a b σ A B α _hα ha hb _pa _pb ca cb hA hB hdens
  obtain ⟨d, hd, hhit⟩ := hdens
  obtain ⟨k, hk, hscale⟩ := scaleBounds A B α hA hB
  have hdr : 0 < (d : ℝ) := by exact_mod_cast hd
  refine ⟨k / d, 2, div_pos hk hdr, by norm_num, ?_⟩
  filter_upwards [hscale] with L hL
  obtain ⟨hL, lo, hi⟩ := hL
  have hc := countBounds a b σ A B ha hb ca cb L hL
  have hnat := (hhit (min (A (L/2)) (B (L/2)))).trans (Nat.mul_le_mul_left d hc.1)
  have hreal : ((min (A (L/2)) (B (L/2)) : ℕ) : ℝ) ≤ (d : ℝ) * (sumCount a b σ A L : ℝ) := by exact_mod_cast hnat
  constructor
  · calc k / (d : ℝ) * L ^ α = (k * L ^ α) / (d : ℝ) := by ring
         _ ≤ _ := (div_le_iff₀ hdr).2 (by simpa only [mul_comm (sumCount a b σ A L : ℝ)] using lo.trans hreal)
  · exact (Nat.cast_le.mpr hc.2).trans hi
