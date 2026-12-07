import OMAStatements.S_oeis_a272515
import Mathlib

namespace A272515
open Finset

lemma cb_bound (j : ℕ) : j.centralBinom ^ 2 * (2 * j + 1) ≤ 16 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.succ_mul_centralBinom_succ j
    have h2 : (j + 1) ^ 2 * ((j + 1).centralBinom ^ 2 * (2 * (j + 1) + 1)) ≤ (j + 1) ^ 2 * 16 ^ (j + 1) := by
      calc (j + 1) ^ 2 * ((j + 1).centralBinom ^ 2 * (2 * (j + 1) + 1))
          = (2 * (2 * j + 1) * j.centralBinom) ^ 2 * (2 * j + 3) := by rw [← h]; ring
        _ = j.centralBinom ^ 2 * (2 * j + 1) * (4 * (2 * j + 1) * (2 * j + 3)) := by ring
        _ ≤ 16 ^ j * (16 * (j + 1) ^ 2) := Nat.mul_le_mul ih (by nlinarith)
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h2 (Nat.pow_pos (Nat.succ_pos j))

abbrev w (s : ℕ) : ℕ := s.choose (s / 2)

lemma w_bound (s : ℕ) : w s ^ 2 * (s + 1) ≤ 4 ^ s := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' s
  · simpa [w, Nat.centralBinom_eq_two_mul_choose, pow_mul] using cb_bound j
  · have h : 2 * w (2 * j + 1) = (j + 1).centralBinom := by
      rw [w, show (2 * j + 1) / 2 = j by omega, Nat.centralBinom_eq_two_mul_choose,
        show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Nat.choose_succ_succ', Nat.choose_symm_half]
      ring
    have h1 := cb_bound (j + 1)
    rw [← h] at h1
    have h3 : (4 : ℕ) ^ (2 * j + 1) * 4 = 16 ^ (j + 1) := by
      rw [show (16 : ℕ) = 4 ^ 2 by rfl, ← pow_mul, ← pow_succ]; congr 1
    nlinarith

def W (n : ℕ) : ℕ := ∑ s ∈ range (n + 1), n.choose s * w s

lemma sum3 (n : ℕ) : ∑ s ∈ range (n + 1), (n.choose s : ℝ) * 2 ^ s = 3 ^ n := by
  have h := add_pow (2 : ℝ) 1 n
  norm_num at h
  rw [h]
  exact sum_congr rfl fun _ _ => by ring

lemma W_sq (n : ℕ) : (W n : ℝ) ^ 2 * (2 * (n + 1)) ≤ 3 * 9 ^ n := by
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul (range (n + 1))
    (r := fun s => (n.choose s : ℝ) * w s)
    (f := fun s => (n.choose s : ℝ) * 2 ^ s / (s + 1))
    (g := fun s => (n.choose s : ℝ) * ((w s : ℝ) ^ 2 * (s + 1) / 2 ^ s))
    (fun _ _ => by positivity) (fun _ _ => by positivity) (fun _ _ => le_of_eq (by field_simp))
  have hg : ∑ s ∈ range (n + 1), (n.choose s : ℝ) * ((w s : ℝ) ^ 2 * (s + 1) / 2 ^ s) ≤ 3 ^ n := by
    rw [← sum3]
    refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have h4 : (w s : ℝ) ^ 2 * (s + 1) ≤ 4 ^ s := by exact_mod_cast w_bound s
    linarith [show (4 : ℝ) ^ s = 2 ^ s * 2 ^ s by rw [← mul_pow]; norm_num]
  have hf : (∑ s ∈ range (n + 1), (n.choose s : ℝ) * 2 ^ s / (s + 1)) * (2 * (n + 1)) ≤ 3 ^ (n + 1) := by
    rw [← sum3 (n + 1), sum_range_succ' _ (n + 1), sum_mul]
    have h : ∀ s ∈ range (n + 1),
        (n.choose s : ℝ) * 2 ^ s / (s + 1) * (2 * (n + 1)) = ((n + 1).choose (s + 1) : ℝ) * 2 ^ (s + 1) := by
      intro s _
      have e : ((n : ℝ) + 1) * n.choose s = (n + 1).choose (s + 1) * (s + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq n s
      field_simp; rw [pow_succ]; linear_combination (2 : ℝ) ^ s * 2 * e
    rw [sum_congr rfl h]; simp
  have hW : (W n : ℝ) = ∑ s ∈ range (n + 1), (n.choose s : ℝ) * w s := by simp [W]
  rw [hW]
  have hf0 : 0 ≤ ∑ s ∈ range (n + 1), (n.choose s : ℝ) * 2 ^ s / (s + 1) :=
    sum_nonneg fun _ _ => by positivity
  calc (∑ s ∈ range (n + 1), (n.choose s : ℝ) * w s) ^ 2 * (2 * (n + 1))
      ≤ ((∑ s ∈ range (n + 1), (n.choose s : ℝ) * 2 ^ s / (s + 1)) * (2 * (n + 1))) * 3 ^ n := by
        nlinarith [mul_le_mul_of_nonneg_left hg hf0]
    _ ≤ 3 ^ (n + 1) * 3 ^ n := mul_le_mul_of_nonneg_right hf (by positivity)
    _ = 3 * 9 ^ n := by rw [show (9 : ℝ) = 3 * 3 by norm_num, mul_pow]; ring

lemma W_tendsto : Filter.Tendsto (fun n : ℕ => (W n : ℝ) / 3 ^ n) Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun n : ℕ => 3 / (2 * ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 / 2 : ℝ)
    rw [mul_zero] at this
    exact this.congr fun n => by field_simp
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_)
    (by simpa using (Real.continuous_sqrt.tendsto 0).comp h0)
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity),
    show ((3 : ℝ) ^ n) ^ 2 = 9 ^ n by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  linarith [W_sq n]

abbrev fib {n : ℕ} (f : Fin n → Fin 3) (i : Fin 3) : Finset (Fin n) := univ.filter (f · = i)

abbrev G (n : ℕ) : Finset (Finpartition (univ : Finset (Fin n))) :=
  univ.filter fun P => P.parts.card = 3 ∧ ∀ s ∈ P.parts, ∀ t ∈ P.parts, s ≠ t → s.card ≠ t.card

abbrev D (n : ℕ) : Finset (Fin n → Fin 3) :=
  univ.filter fun f => (∀ i, (fib f i).Nonempty) ∧ ∀ i j, i ≠ j → (fib f i).card ≠ (fib f j).card

abbrev Dom (n : ℕ) := Σ P : {P // P ∈ G n}, (Fin 3 ≃ P.1.parts)

noncomputable def Psi {n : ℕ} (p : Dom n) : Fin n → Fin 3 :=
  fun x => p.2.symm ⟨p.1.1.part x, p.1.1.part_mem.2 (mem_univ x)⟩

lemma fib_Psi {n : ℕ} (p : Dom n) (i : Fin 3) : fib (Psi p) i = (p.2 i).1 := by
  ext x
  simp only [fib, Psi, mem_filter, mem_univ, true_and, Equiv.symm_apply_eq]
  exact ⟨fun h => by rw [← congrArg Subtype.val h]; exact p.1.1.mem_part_self.2 (mem_univ x),
    fun h => Subtype.ext (p.1.1.part_eq_of_mem (p.2 i).2 h)⟩

lemma Psi_inj (n : ℕ) : Function.Injective (@Psi n) := by
  rintro ⟨⟨P, hP⟩, e⟩ ⟨⟨Q, hQ⟩, e'⟩ h
  have hf : ∀ i, (e i).1 = (e' i).1 := fun i => by rw [← fib_Psi ⟨⟨P, hP⟩, e⟩, ← fib_Psi ⟨⟨Q, hQ⟩, e'⟩, h]
  have hPQ : P = Q := Finpartition.ext <| Finset.ext fun B => by
    constructor <;> intro hB
    · obtain ⟨i, hi⟩ := e.surjective ⟨B, hB⟩
      have h1 : B = (e' i).1 := (congrArg Subtype.val hi).symm.trans (hf i)
      rw [h1]; exact (e' i).2
    · obtain ⟨i, hi⟩ := e'.surjective ⟨B, hB⟩
      have h1 : B = (e i).1 := (congrArg Subtype.val hi).symm.trans (hf i).symm
      rw [h1]; exact (e i).2
  subst hPQ
  exact Sigma.ext rfl (heq_of_eq (Equiv.ext fun i => Subtype.ext (hf i)))

lemma card_Dom (n : ℕ) : Fintype.card (Dom n) = (G n).card * 6 := by
  rw [Fintype.card_sigma]
  have : ∀ P : {P // P ∈ G n}, Fintype.card (Fin 3 ≃ P.1.parts) = 6 := fun P => by
    have h := (mem_filter.1 P.2).2.1
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Finset.equivFinOfCardEq h))]
    simp [Fintype.card_perm]; rfl
  simp [this]

lemma D_sub (n : ℕ) : D n ⊆ univ.image (@Psi n) := by
  intro f hf
  obtain ⟨hne, hd⟩ := (mem_filter.1 hf).2
  have hinj : Function.Injective (fib f) := fun i j hij => by_contra fun h => hd i j h (by rw [hij])
  let P : Finpartition (univ : Finset (Fin n)) :=
    Finpartition.ofExistsUnique (univ.image (fib f)) (fun _ _ => subset_univ _)
      (fun x _ => ⟨fib f (f x), ⟨mem_image_of_mem _ (mem_univ _), by simp⟩,
        fun t ⟨ht, hxt⟩ => by obtain ⟨j, -, rfl⟩ := mem_image.1 ht; rw [(mem_filter.1 hxt).2]⟩)
      (fun h0 => by obtain ⟨j, -, hj⟩ := mem_image.1 h0; exact (hne j).ne_empty hj)
  have hcard : P.parts.card = 3 := by change (univ.image (fib f)).card = 3; rw [card_image_of_injective _ hinj]; rfl
  have hPG : P ∈ G n := mem_filter.2 ⟨mem_univ _, hcard, fun s hs t ht hst => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hs; obtain ⟨j, -, rfl⟩ := mem_image.1 ht
    exact hd i j (fun h => hst (by rw [h]))⟩
  let g : Fin 3 → P.parts := fun i => ⟨fib f i, mem_image_of_mem _ (mem_univ _)⟩
  have hgi : Function.Injective g := fun i j h => hinj (congrArg Subtype.val h)
  have hgs : Function.Surjective g := fun ⟨B, hB⟩ => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hB; exact ⟨i, rfl⟩
  refine mem_image.2 ⟨⟨⟨P, hPG⟩, Equiv.ofBijective g ⟨hgi, hgs⟩⟩, mem_univ _, funext fun x => ?_⟩
  rw [Psi, Equiv.symm_apply_eq]; change ⟨P.part x, _⟩ = g (f x)
  exact Subtype.ext (P.part_eq_of_mem (g (f x)).2 (by simp [g, fib]))

lemma card_Z (n : ℕ) (i : Fin 3) : (univ.filter fun f : Fin n → Fin 3 => fib f i = ∅).card ≤ 2 ^ n := by
  refine (card_le_card (t := Fintype.piFinset fun _ : Fin n => (univ : Finset (Fin 3)).erase i)
    fun f hf => Fintype.mem_piFinset.2 fun x => mem_erase.2 ⟨fun hx => ?_, mem_univ _⟩).trans (by simp)
  have h0 : fib f i = ∅ := (mem_filter.1 hf).2
  exact notMem_empty x (h0 ▸ mem_filter.2 ⟨mem_univ _, hx⟩)

lemma card_E (n : ℕ) (i j : Fin 3) (hij : i ≠ j) :
    (univ.filter fun f : Fin n → Fin 3 => (fib f i).card = (fib f j).card).card ≤ W n := by
  have hfin : ∀ a b : Fin 3, (a = i ↔ b = i) → ((a = i ∨ a = j) ↔ (b = i ∨ b = j)) → a = b := by
    revert i j hij; decide
  refine (card_le_card_of_injOn (t := (univ : Finset (Fin n)).powerset.sigma fun U => powersetCard (U.card / 2) U)
    (fun f => ⟨fib f i ∪ fib f j, fib f i⟩) ?_ ?_).trans (le_of_eq ?_)
  · intro f hf
    have hdis : Disjoint (fib f i) (fib f j) := disjoint_left.2 fun x hx hx' =>
      hij ((mem_filter.1 hx).2.symm.trans (mem_filter.1 hx').2)
    refine mem_sigma.2 ⟨mem_powerset.2 (subset_univ _), mem_powersetCard.2 ⟨subset_union_left, ?_⟩⟩
    have hc : (fib f i).card = (fib f j).card := (mem_filter.1 hf).2
    show (fib f i).card = (fib f i ∪ fib f j).card / 2
    rw [card_union_of_disjoint hdis, ← hc]; omega
  · intro f _ g _ hfg
    simp only [Sigma.mk.injEq] at hfg
    funext x
    exact hfin (f x) (g x) (by simpa using Finset.ext_iff.1 (eq_of_heq hfg.2) x)
      (by simpa using Finset.ext_iff.1 hfg.1 x)
  · simp only [card_sigma, card_powersetCard]
    rw [sum_powerset_apply_card w]; simp [W]

lemma lower (n : ℕ) : 3 ^ n ≤ (G n).card * 6 + 3 * 2 ^ n + 3 * W n := by
  let Z (i : Fin 3) := univ.filter fun f : Fin n → Fin 3 => fib f i = ∅
  let E (i : Fin 3) := univ.filter fun f : Fin n → Fin 3 => (fib f i).card = (fib f (i + 1)).card
  have hcov : (univ : Finset (Fin n → Fin 3)) ⊆ D n ∪ univ.biUnion Z ∪ univ.biUnion E := by
    intro f _
    by_cases hf : f ∈ D n
    · simp [hf]
    · simp only [D, mem_filter, mem_univ, true_and, not_and_or] at hf
      push Not at hf
      simp only [mem_union, mem_biUnion, mem_univ, true_and, Z, E, mem_filter]
      rcases hf with ⟨i, hi⟩ | ⟨i, j, hij, hc⟩
      · exact Or.inl (Or.inr ⟨i, hi⟩)
      · right
        have hpair : ∀ a b : Fin 3, a ≠ b → ∃ k : Fin 3, (a = k ∧ b = k + 1) ∨ (b = k ∧ a = k + 1) := by decide
        obtain ⟨k, ⟨hi, hj⟩ | ⟨hj, hi⟩⟩ := hpair i j hij
        · rw [hi, hj] at hc; exact ⟨k, hc⟩
        · rw [hi, hj] at hc; exact ⟨k, hc.symm⟩
  have h1 : (D n).card ≤ (G n).card * 6 :=
    (card_le_card (D_sub n)).trans <| card_image_le.trans (by rw [card_univ, card_Dom])
  have h2 : (univ.biUnion Z).card ≤ 3 * 2 ^ n := card_biUnion_le.trans <|
    (sum_le_sum fun i _ => card_Z n i).trans (by simp)
  have h3 : (univ.biUnion E).card ≤ 3 * W n := card_biUnion_le.trans <|
    (sum_le_sum fun i _ => card_E n i (i + 1) (by fin_cases i <;> decide)).trans (by simp)
  have h4 := card_le_card hcov
  have h5 := card_union_le (D n ∪ univ.biUnion Z) (univ.biUnion E)
  have h6 := card_union_le (D n) (univ.biUnion Z)
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin] at h4
  omega

lemma final : Filter.Tendsto (fun n : ℕ => ((G n).card : ℝ) / ((3 : ℝ) ^ n / 6)) Filter.atTop (nhds 1) := by
  have hlow : Filter.Tendsto (fun n : ℕ => 1 - 3 * (2 / 3 : ℝ) ^ n - 3 * ((W n : ℝ) / 3 ^ n))
      Filter.atTop (nhds 1) := by
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (h2.const_mul 3)).sub (W_tendsto.const_mul 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_) (fun n => ?_)
  · have h' : (3 : ℝ) ^ n ≤ (G n).card * 6 + 3 * 2 ^ n + 3 * W n := by exact_mod_cast lower n
    show 1 - 3 * (2 / 3 : ℝ) ^ n - 3 * ((W n : ℝ) / 3 ^ n) ≤ ((G n).card : ℝ) / ((3 : ℝ) ^ n / 6)
    rw [div_pow, div_div_eq_mul_div, le_div_iff₀ (by positivity)]
    have e : (1 - 3 * ((2 : ℝ) ^ n / 3 ^ n) - 3 * ((W n : ℝ) / 3 ^ n)) * 3 ^ n =
        3 ^ n - 3 * 2 ^ n - 3 * W n := by field_simp
    rw [e]; linarith
  · have hup : (G n).card * 6 ≤ 3 ^ n := by
      have := Fintype.card_le_of_injective (@Psi n) (Psi_inj n)
      rw [card_Dom] at this; simpa using this
    have h' : ((G n).card : ℝ) * 6 ≤ 3 ^ n := by exact_mod_cast hup
    show ((G n).card : ℝ) / ((3 : ℝ) ^ n / 6) ≤ 1
    rw [div_div_eq_mul_div, div_le_one (by positivity)]; exact h'

end A272515

theorem OMA.solution : type_of% @OMA.S_oeis_a272515.main := A272515.final
