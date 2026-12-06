import FormalConjectures.ErdosProblems.«888»

namespace OMA.E888
open Finset Erdos888

lemma cs_bound {α β : Type} [DecidableEq α] [DecidableEq β] (E : Finset (α × β)) (U : Finset α) (V : Finset β) (hE : E ⊆ U ×ˢ V) (t : ℕ)
    (hcod : ∀ u ∈ U, ∀ u' ∈ U, u ≠ u' → (V.filter fun v => (u, v) ∈ E ∧ (u', v) ∈ E).card ≤ t) :
    E.card ^ 2 ≤ V.card * (E.card + t * U.card ^ 2) := by
  have hcard : E.card = ∑ v ∈ V, ∑ u ∈ U, if (u, v) ∈ E then 1 else 0 := by
    have h1 : E = (U ×ˢ V).filter (· ∈ E) := by ext x; simp only [mem_filter, iff_and_self]; exact fun h => hE h
    conv_lhs => rw [h1]
    rw [card_filter, sum_product_right]
  have hsq : ∑ v ∈ V, (∑ u ∈ U, if (u, v) ∈ E then 1 else 0) ^ 2 ≤ E.card + t * U.card ^ 2 := by
    have e1 : ∑ v ∈ V, (∑ u ∈ U, if (u, v) ∈ E then 1 else 0) ^ 2 =
        ∑ u ∈ U, ∑ u' ∈ U, ∑ v ∈ V, ((if (u, v) ∈ E then 1 else 0) * (if (u', v) ∈ E then 1 else 0) : ℕ) := by
      simp only [sq, sum_mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
    rw [e1]
    have e2 : ∀ u ∈ U, ∀ u' ∈ U, ∑ v ∈ V, ((if (u, v) ∈ E then 1 else 0) * (if (u', v) ∈ E then 1 else 0) : ℕ) ≤
        (if u = u' then ∑ v ∈ V, if (u, v) ∈ E then 1 else 0 else 0) + t := fun u hu u' hu' => by
      by_cases h : u = u'
      · subst h; rw [if_pos rfl]
        exact (sum_le_sum fun v _ => by split_ifs <;> simp).trans (Nat.le_add_right _ _)
      · rw [if_neg h, zero_add]
        exact (le_of_eq (by rw [card_filter]; exact sum_congr rfl fun v _ => by split_ifs <;> simp_all)).trans (hcod u hu u' hu' h)
    calc _ ≤ ∑ u ∈ U, ∑ u' ∈ U, ((if u = u' then ∑ v ∈ V, if (u, v) ∈ E then 1 else 0 else 0) + t) :=
          sum_le_sum fun u hu => sum_le_sum fun u' hu' => e2 u hu u' hu'
      _ = ∑ u ∈ U, ((∑ v ∈ V, if (u, v) ∈ E then 1 else 0) + U.card * t) :=
          sum_congr rfl fun u hu => by rw [sum_add_distrib, sum_ite_eq, if_pos hu, sum_const, smul_eq_mul]
      _ = E.card + t * U.card ^ 2 := by rw [sum_add_distrib, ← sum_comm, ← hcard, sum_const, smul_eq_mul]; ring
  calc E.card ^ 2 = (∑ v ∈ V, ∑ u ∈ U, if (u, v) ∈ E then 1 else 0) ^ 2 := by rw [← hcard]
    _ ≤ V.card * ∑ v ∈ V, (∑ u ∈ U, if (u, v) ∈ E then 1 else 0) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := Nat.mul_le_mul_left _ hsq

lemma k222 (X Y Z : Finset ℕ) (H : Finset (ℕ × ℕ × ℕ)) (hH : H ⊆ X ×ˢ (Y ×ˢ Z))
    (hfree : ∀ x x' y y' z z', (x, y, z) ∈ H → (x, y', z') ∈ H → (x', y, z') ∈ H → (x', y', z) ∈ H → x = x' ∨ y = y' ∨ z = z')
    (M : ℕ) (hX : M ≤ X.card) (hY : M ≤ Y.card) (hZ : M ≤ Z.card) :
    M * H.card ^ 4 ≤ 6 * (X.card * Y.card * Z.card) ^ 4 := by
  have hcod : ∀ u ∈ X, ∀ u' ∈ X, u ≠ u' → ((Y ×ˢ Z).filter fun v => (u, v) ∈ H ∧ (u', v) ∈ H).card ≤ Nat.sqrt (Z.card * (Y.card * Z.card + Y.card ^ 2)) := by
    intro u _ u' _ huu
    have hGs : (Y ×ˢ Z).filter (fun v => (u, v) ∈ H ∧ (u', v) ∈ H) ⊆ Y ×ˢ Z := filter_subset ..
    have h1 := cs_bound _ Y Z hGs 1 fun v _ v' _ hvv => card_le_one.2 fun a ha b hb => by
      have ha1 := (mem_filter.1 (mem_filter.1 ha).2.1).2; have ha2 := (mem_filter.1 (mem_filter.1 ha).2.2).2
      have hb1 := (mem_filter.1 (mem_filter.1 hb).2.1).2; have hb2 := (mem_filter.1 (mem_filter.1 hb).2.2).2
      exact (hfree u u' v v' a b ha1.1 hb2.1 hb1.2 ha2.2).elim (absurd · huu) fun h => h.elim (absurd · hvv) id
    have hGc := (card_le_card hGs).trans (card_product Y Z).le
    rw [Nat.le_sqrt']; exact h1.trans (Nat.mul_le_mul_left _ (by linarith))
  have h2 := cs_bound H X (Y ×ˢ Z) hH _ hcod; rw [card_product] at h2
  have ht2 := Nat.sqrt_le' (Z.card * (Y.card * Z.card + Y.card ^ 2))
  have hexyz : H.card ≤ X.card * Y.card * Z.card := (card_le_card hH).trans_eq (by rw [card_product, card_product, mul_assoc])
  generalize Nat.sqrt (Z.card * (Y.card * Z.card + Y.card ^ 2)) = t at h2 ht2
  generalize X.card = x at *; generalize Y.card = y at *; generalize Z.card = z at *; generalize H.card = e at *
  have h1 : e ^ 4 ≤ (y * z * (e + t * x ^ 2)) ^ 2 := by calc e ^ 4 = (e ^ 2) ^ 2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left h2 2
  have h3 : (e + t * x ^ 2) ^ 2 ≤ 2 * (e ^ 2 + t ^ 2 * x ^ 4) := by zify; nlinarith [sq_nonneg ((e : ℤ) - t * x ^ 2)]
  have h5 : M * (z * (y * z + y ^ 2)) ≤ 2 * (y ^ 2 * z ^ 2) := by
    nlinarith [Nat.mul_le_mul_right (y * z * z) hY, Nat.mul_le_mul_right (y * y * z) hZ]
  have h6 : M * (x * y * z) ^ 2 ≤ x ^ 4 * (y ^ 2 * z ^ 2) := by
    rcases Nat.eq_zero_or_pos x with rfl | h0
    · simp
    · calc M * (x * y * z) ^ 2 ≤ x * (x * y * z) ^ 2 := Nat.mul_le_mul_right _ hX
        _ = x ^ 3 * (y ^ 2 * z ^ 2) := by ring
        _ ≤ x ^ 4 * (y ^ 2 * z ^ 2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h0 (by norm_num))
  calc M * e ^ 4 ≤ M * ((y * z) ^ 2 * (2 * ((x * y * z) ^ 2 + z * (y * z + y ^ 2) * x ^ 4))) :=
        Nat.mul_le_mul_left _ (h1.trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ (h3.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.pow_le_pow_left hexyz 2) (Nat.mul_le_mul_right _ ht2))))))
    _ = 2 * (y * z) ^ 2 * (M * (x * y * z) ^ 2) + 2 * (y * z) ^ 2 * x ^ 4 * (M * (z * (y * z + y ^ 2))) := by ring
    _ ≤ 2 * (y * z) ^ 2 * (x ^ 4 * (y ^ 2 * z ^ 2)) + 2 * (y * z) ^ 2 * x ^ 4 * (2 * (y ^ 2 * z ^ 2)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h6) (Nat.mul_le_mul_left _ h5)
    _ = 6 * (x * y * z) ^ 4 := by ring

lemma four_sym {A : Finset ℕ} {n : ℕ} (hA : RequiredCondition A n) {a b c d : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) (hs : ∃ r, a * b * c * d = r * r) :
    a * b = c * d ∨ a * c = b * d ∨ a * d = b * c := by
  have mm {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
      (h1 : a ≤ b) (h2 : a ≤ c) (h3 : b ≤ d) (h4 : c ≤ d) (hs : ∃ r, a * b * c * d = r * r) : a * d = b * c := by
    obtain ⟨r, hr⟩ := hs
    rcases le_total b c with h | h
    · exact hA.2 a ha b hb c hc d hd h1 h h4 ⟨r, hr⟩
    · have := hA.2 a ha c hc b hb d hd h2 h h3 ⟨r, by rw [← hr]; ring⟩; linarith
  wlog hab : a ≤ b generalizing a b c d
  · rcases this hb ha hc hd (by obtain ⟨r, hr⟩ := hs; exact ⟨r, by rw [← hr]; ring⟩) (le_of_not_ge hab) with h | h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))
  wlog hcd : c ≤ d generalizing a b c d
  · rcases this ha hb hd hc (by obtain ⟨r, hr⟩ := hs; exact ⟨r, by rw [← hr]; ring⟩) hab (le_of_not_ge hcd) with h | h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))
  wlog hac : a ≤ c generalizing a b c d
  · rcases this hc hd ha hb (by obtain ⟨r, hr⟩ := hs; exact ⟨r, by rw [← hr]; ring⟩) hcd hab (le_of_not_ge hac) with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  rcases le_total b d with hbd | hdb
  · exact Or.inr (Or.inr (mm ha hb hc hd hab hac hbd hcd hs))
  · exact Or.inl (mm ha hc hd hb hac (hac.trans hcd) (hcd.trans hdb) hdb (by obtain ⟨r, hr⟩ := hs; exact ⟨r, by rw [← hr]; ring⟩))

lemma pattern {A : Finset ℕ} {n : ℕ} (hA : RequiredCondition A n) {k x x' y y' z z' : ℕ}
    (h1 : k * x * y * z ∈ A) (h2 : k * x * y' * z' ∈ A) (h3 : k * x' * y * z' ∈ A) (h4 : k * x' * y' * z ∈ A) :
    x = x' ∨ y = y' ∨ z = z' := by
  have hp1 : 0 < k * x * y * z := (mem_Ioc.1 (hA.1 h1)).1
  have hp2 : 0 < k * x * y' * z' := (mem_Ioc.1 (hA.1 h2)).1
  have hp3 : 0 < k * x' * y * z' := (mem_Ioc.1 (hA.1 h3)).1
  have hk : 0 < k := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hp1))
  have hx : 0 < x := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hp1))
  have hy : 0 < y := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hp1)
  have hz : 0 < z := Nat.pos_of_mul_pos_left hp1
  have hy' : 0 < y' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hp2)
  have hz' : 0 < z' := Nat.pos_of_mul_pos_left hp2
  have hx' : 0 < x' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hp3))
  rcases four_sym hA h1 h2 h3 h4 ⟨k * k * x * x' * y * y' * z * z', by ring⟩ with h | h | h
  · exact Or.inl (Nat.mul_self_inj.1 (Nat.eq_of_mul_eq_mul_right (by positivity : 0 < k * k * y * y' * z * z') (by linarith)))
  · exact Or.inr (Or.inl (Nat.mul_self_inj.1 (Nat.eq_of_mul_eq_mul_right (by positivity : 0 < k * k * x * x' * z * z') (by linarith))))
  · exact Or.inr (Or.inr (Nat.mul_self_inj.1 (Nat.eq_of_mul_eq_mul_right (by positivity : 0 < k * k * x * x' * y * y') (by linarith))))

def cls (j : ℕ) : Finset ℕ := (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
noncomputable def w (j : ℕ) : ℝ := ((cls j).card : ℝ) / 2 ^ j
lemma cls_mem {j p : ℕ} (hp : p ∈ cls j) : 2 ^ j ≤ p ∧ p < 2 ^ (j + 1) ∧ p.Prime :=
  ⟨(mem_Ico.1 (mem_filter.1 hp).1).1, (mem_Ico.1 (mem_filter.1 hp).1).2, (mem_filter.1 hp).2⟩

lemma select (M J0 : ℕ) (S : ℝ) (hS : 0 ≤ S) : ∃ G : Finset ℕ, ∃ J1 : ℕ,
    (∀ j ∈ G, J0 ≤ j ∧ j < J1 ∧ M ≤ (cls j).card) ∧ S ≤ ∑ j ∈ G, w j ∧ ∑ j ∈ G, w j ≤ S + 1 := by
  classical
  let hsum (J : ℕ) : ℝ := ∑ j ∈ range J, if M ≤ (cls j).card then w j else 0
  have hw0 (j : ℕ) : 0 ≤ w j := by unfold w; positivity
  have hw1 (j : ℕ) : w j ≤ 1 := by
    unfold w; rw [div_le_one (by positivity)]
    exact_mod_cast (card_filter_le _ _).trans (by rw [Nat.card_Ico, pow_succ]; omega)
  have hpb (J : ℕ) : ∑ p ∈ (range (2 ^ J)).filter Nat.Prime, (1 : ℝ) / p ≤ ∑ j ∈ range J, w j := by
    induction J with
    | zero => rw [show (range (2 ^ 0)).filter Nat.Prime = ∅ by decide]; simp
    | succ J ih =>
      have hsp : (range (2 ^ (J + 1))).filter Nat.Prime = (range (2 ^ J)).filter Nat.Prime ∪ cls J := by
        unfold cls; rw [← filter_union, range_eq_Ico, range_eq_Ico, Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ J))]
      have hdj : Disjoint ((range (2 ^ J)).filter Nat.Prime) (cls J) := disjoint_left.2 fun p h1 h2 => by
        have := mem_range.1 (mem_filter.1 h1).1; have := (cls_mem h2).1; omega
      have hrl : ∑ p ∈ cls J, (1 : ℝ) / p ≤ w J := by
        have h1 := sum_le_card_nsmul (cls J) (fun p => (1 : ℝ) / p) ((1 : ℝ) / 2 ^ J) fun p hp =>
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (cls_mem hp).1)
        rw [nsmul_eq_mul] at h1; unfold w; linarith [show ((cls J).card : ℝ) * (1 / 2 ^ J) = (cls J).card / 2 ^ J by ring]
      rw [hsp, sum_union hdj, sum_range_succ]; linarith
  have hex : ∃ J, J0 ≤ J ∧ hsum J0 + S ≤ hsum J := by
    have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg (f := Set.indicator {p : ℕ | p.Prime} fun n : ℕ => (1 : ℝ) / n)
      fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _).1 not_summable_one_div_on_primes
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.1 hdiv (hsum J0 + S + 2 * M)).exists
    have hNw : hsum J0 + S + 2 * M ≤ ∑ j ∈ range N, w j := hN.trans (by
      rw [show ∑ i ∈ range N, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i = ∑ p ∈ (range N).filter Nat.Prime, (1 : ℝ) / p by
        rw [sum_filter]; exact sum_congr rfl fun _ _ => by simp [Set.indicator_apply]]
      exact (sum_le_sum_of_subset_of_nonneg (fun p hp => by rw [mem_filter, mem_range] at hp ⊢; exact ⟨hp.1.trans Nat.lt_two_pow_self, hp.2⟩) fun _ _ _ => by positivity).trans (hpb N))
    have hN2 : ∑ j ∈ range N, w j ≤ hsum N + 2 * M := by
      have h1 : ∑ j ∈ range N, w j ≤ ∑ j ∈ range N, ((if M ≤ (cls j).card then w j else 0) + M * (1 / 2 : ℝ) ^ j) := sum_le_sum fun j _ => by
        split_ifs with hc
        · linarith [show (0 : ℝ) ≤ M * (1 / 2 : ℝ) ^ j by positivity]
        · unfold w; push Not at hc; have : ((cls j).card : ℝ) ≤ M := by exact_mod_cast hc.le
          rw [zero_add, one_div, inv_pow, ← div_eq_mul_inv]; gcongr
      rw [sum_add_distrib, ← mul_sum] at h1
      linarith [mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (Nat.cast_nonneg M)]
    refine ⟨max N J0, le_max_right _ _, (by linarith : hsum J0 + S ≤ hsum N).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _)) fun j _ _ => by split_ifs <;> [exact hw0 j; exact le_rfl])⟩
  obtain ⟨J1, ⟨h1, h2⟩, hmin⟩ : ∃ J1, (J0 ≤ J1 ∧ hsum J0 + S ≤ hsum J1) ∧ ∀ m < J1, ¬ (J0 ≤ m ∧ hsum J0 + S ≤ hsum m) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  refine ⟨(Ico J0 J1).filter fun j => M ≤ (cls j).card, J1, fun j hj => by rw [mem_filter, mem_Ico] at hj; exact ⟨hj.1.1, hj.1.2, hj.2⟩, ?_⟩
  have hW : ∑ j ∈ (Ico J0 J1).filter fun j => M ≤ (cls j).card, w j = hsum J1 - hsum J0 := by rw [sum_filter, sum_Ico_eq_sub _ h1]
  rw [hW]; refine ⟨by linarith, ?_⟩
  rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
  · linarith
  · have h3 : hsum (J1 - 1) < hsum J0 + S := by_contra fun hcon => hmin (J1 - 1) (by omega) ⟨by omega, not_lt.1 hcon⟩
    have h4 : hsum J1 ≤ hsum (J1 - 1) + 1 := by
      have hJ : J1 = J1 - 1 + 1 := by omega
      conv_lhs => rw [hJ]
      dsimp [hsum]; rw [sum_range_succ]; split_ifs <;> linarith [hw1 (J1 - 1)]
    linarith

def exc (G : Finset ℕ) (n : ℕ) : Finset ℕ := (Ioc 0 n).filter fun a => ∀ j ∈ G, ∀ p ∈ cls j, ¬ p ∣ a

lemma exc_bound (G : Finset ℕ) (n : ℕ) :
    ((exc G n).card : ℝ) ≤ n * Real.exp (-(∑ j ∈ G, w j) / 2) + ((∏ p ∈ G.biUnion cls, p : ℕ) : ℝ) := by
  have hP : ∀ p ∈ G.biUnion cls, p.Prime := fun p hp => by obtain ⟨_, _, hj⟩ := mem_biUnion.1 hp; exact (cls_mem hj).2.2
  have hm0 : (∏ p ∈ G.biUnion cls, p) ≠ 0 := prod_ne_zero_iff.2 fun p hp => (hP p hp).ne_zero
  have hsub : exc G n ⊆ (Ico 1 (1 + n)).filter (Nat.Coprime (∏ p ∈ G.biUnion cls, p)) := fun a ha => by
    rw [exc, mem_filter, mem_Ioc] at ha; rw [mem_filter, mem_Ico]
    refine ⟨by omega, Nat.coprime_prod_left_iff.2 fun p hp => ?_⟩
    obtain ⟨j, hj, hpj⟩ := mem_biUnion.1 hp; exact (cls_mem hpj).2.2.coprime_iff_not_dvd.2 (ha.2 j hj p hpj)
  have hc := (card_le_card hsub).trans (Nat.Ico_filter_coprime_le 1 n hm0)
  have ht : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → ((Nat.totient (∏ p ∈ P, p) : ℕ) : ℝ) ≤ ((∏ p ∈ P, p : ℕ) : ℝ) * Real.exp (-∑ p ∈ P, (1 : ℝ) / p) := fun P => by
    induction P using Finset.induction_on with
    | empty => intro _; simp
    | insert q P hq ih =>
      intro hP'; have hqp := hP' q (mem_insert_self _ _); have hP'' : ∀ p ∈ P, p.Prime := fun p hp => hP' p (mem_insert_of_mem hp)
      have hcop : Nat.Coprime q (∏ p ∈ P, p) := Nat.coprime_prod_right_iff.2 fun p hp => (Nat.coprime_primes hqp (hP'' p hp)).2 fun h => hq (h ▸ hp)
      rw [prod_insert hq, sum_insert hq, Nat.totient_mul hcop, Nat.totient_prime hqp, neg_add, Real.exp_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pred hqp.pos]
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
      have hb : (q : ℝ) - 1 ≤ q * Real.exp (-(1 / (q : ℝ))) := by
        calc (q : ℝ) - 1 = q * (-(1 / (q : ℝ)) + 1) := by field_simp; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hq0.le
      exact (mul_le_mul hb (ih hP'') (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have ht' := ht _ hP
  have hsumP : (∑ j ∈ G, w j) / 2 ≤ ∑ p ∈ G.biUnion cls, (1 : ℝ) / p := by
    rw [sum_div, sum_biUnion fun i _ j _ hij => disjoint_left.2 fun p hpi hpj => hij <|
      (Nat.log_eq_of_pow_le_of_lt_pow (cls_mem hpi).1 (cls_mem hpi).2.1).symm.trans (Nat.log_eq_of_pow_le_of_lt_pow (cls_mem hpj).1 (cls_mem hpj).2.1)]
    refine sum_le_sum fun j _ => ?_
    have h1 := card_nsmul_le_sum (cls j) (fun p => (1 : ℝ) / p) ((1 : ℝ) / 2 ^ (j + 1)) fun p hp =>
      one_div_le_one_div_of_le (by exact_mod_cast (cls_mem hp).2.2.pos) (by exact_mod_cast (cls_mem hp).2.1.le)
    rw [nsmul_eq_mul] at h1; unfold w; linarith [show ((cls j).card : ℝ) * (1 / 2 ^ (j + 1)) = (cls j).card / 2 ^ j / 2 by rw [pow_succ]; field_simp]
  generalize (∏ p ∈ G.biUnion cls, p) = m at hm0 hc ht'
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hratio : (Nat.totient m : ℝ) / m ≤ Real.exp (-(∑ j ∈ G, w j) / 2) :=
    (div_le_iff₀ hmpos).2 ((ht'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hmpos.le)).trans_eq (mul_comm ..))
  calc ((exc G n).card : ℝ) ≤ (Nat.totient m : ℝ) * (((n / m : ℕ) : ℝ) + 1) := by exact_mod_cast hc
    _ ≤ (Nat.totient m : ℝ) * (n / m + 1) := mul_le_mul_of_nonneg_left (by linarith [Nat.cast_div_le (α := ℝ) (m := n) (n := m)]) (Nat.cast_nonneg _)
    _ = n * ((Nat.totient m : ℝ) / m) + Nat.totient m := by field_simp
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)) (by exact_mod_cast Nat.totient_le m)

end OMA.E888

open OMA.E888 Finset Erdos888
open scoped Classical

theorem OMA.solution : type_of% @Erdos888.erdos_888.variants.sarkozy := by
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  let S : ℝ := 2 * |Real.log (ε / 8)|
  have hexpS : Real.exp (-S / 2) ≤ ε / 8 := by
    rw [show -S / 2 = -|Real.log (ε / 8)| by dsimp [S]; ring]
    exact (Real.exp_le_exp.2 (neg_abs_le _)).trans_eq (Real.exp_log (by positivity))
  let δ : ℝ := ε / (4 * (S + 1) ^ 3)
  have hδ : 0 < δ := by positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (6 / δ ^ 4)
  have hM' : 6 ≤ M * δ ^ 4 := by rwa [div_le_iff₀ (by positivity)] at hM
  obtain ⟨G1, J1, hG1, hl1, hu1⟩ := select M 0 S (by positivity)
  obtain ⟨G2, J2, hG2, hl2, hu2⟩ := select M J1 S (by positivity)
  obtain ⟨G3, _, hG3, hl3, hu3⟩ := select M J2 S (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge (8 * (((∏ p ∈ G1.biUnion cls, p : ℕ) : ℝ) + (∏ p ∈ G2.biUnion cls, p : ℕ) + (∏ p ∈ G3.biUnion cls, p : ℕ)) / ε)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hp0 : p n 0 := ⟨∅, ⟨empty_subset _, by simp⟩, card_empty⟩
  obtain ⟨A, hA, hcardA⟩ := Nat.findGreatest_spec (P := p n) (Nat.zero_le n) hp0
  rw [Real.norm_natCast, Real.norm_natCast, ← hcardA]
  let Hset (k j1 j2 j3 : ℕ) := (cls j1 ×ˢ (cls j2 ×ˢ cls j3)).filter fun q => k * q.1 * q.2.1 * q.2.2 ∈ A
  let Bset := (G1 ×ˢ (G2 ×ˢ G3)).biUnion fun J => (Ioc 0 (n / 2 ^ (J.1 + J.2.1 + J.2.2))).biUnion fun k => (Hset k J.1 J.2.1 J.2.2).image fun q => k * q.1 * q.2.1 * q.2.2
  have hsub : A ⊆ exc G1 n ∪ exc G2 n ∪ exc G3 n ∪ Bset := fun a ha => by
    have han := mem_Ioc.1 (hA.1 ha)
    by_cases e1 : a ∈ exc G1 n; · simp [e1]
    by_cases e2 : a ∈ exc G2 n; · simp [e2]
    by_cases e3 : a ∈ exc G3 n; · simp [e3]
    have f (G : Finset ℕ) (hG : a ∉ exc G n) : ∃ j ∈ G, ∃ p ∈ cls j, p ∣ a := by_contra fun h => by push Not at h; exact hG (mem_filter.2 ⟨hA.1 ha, h⟩)
    obtain ⟨j1, hj1, p1, hp1, hd1⟩ := f G1 e1; obtain ⟨j2, hj2, p2, hp2, hd2⟩ := f G2 e2; obtain ⟨j3, hj3, p3, hp3, hd3⟩ := f G3 e3
    have c1 := cls_mem hp1; have c2 := cls_mem hp2; have c3 := cls_mem hp3
    have lt12 : p1 < p2 := c1.2.1.trans_le ((Nat.pow_le_pow_right (by norm_num) (by have := (hG1 j1 hj1).2.1; have := (hG2 j2 hj2).1; omega)).trans c2.1)
    have lt23 : p2 < p3 := c2.2.1.trans_le ((Nat.pow_le_pow_right (by norm_num) (by have := (hG2 j2 hj2).2.1; have := (hG3 j3 hj3).1; omega)).trans c3.1)
    have d12 := ((Nat.coprime_primes c1.2.2 c2.2.2).2 (by omega)).mul_dvd_of_dvd_of_dvd hd1 hd2
    obtain ⟨k, hk⟩ := (Nat.Coprime.mul_left ((Nat.coprime_primes c1.2.2 c3.2.2).2 (by omega)) ((Nat.coprime_primes c2.2.2 c3.2.2).2 (by omega))).mul_dvd_of_dvd_of_dvd d12 hd3
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hk; omega
    have hkle : k ≤ n / 2 ^ (j1 + j2 + j3) := (Nat.le_div_iff_mul_le (by positivity)).2 <| calc
      k * 2 ^ (j1 + j2 + j3) = 2 ^ j1 * 2 ^ j2 * 2 ^ j3 * k := by ring
      _ ≤ p1 * p2 * p3 * k := Nat.mul_le_mul_right k (Nat.mul_le_mul (Nat.mul_le_mul c1.1 c2.1) c3.1)
      _ ≤ n := hk.symm.trans_le han.2
    have hkeq : k * p1 * p2 * p3 = a := by rw [hk]; ring
    exact mem_union_right _ (mem_biUnion.2 ⟨(j1, j2, j3), mem_product.2 ⟨hj1, mem_product.2 ⟨hj2, hj3⟩⟩,
      mem_biUnion.2 ⟨k, mem_Ioc.2 ⟨hk0, hkle⟩, mem_image.2 ⟨(p1, p2, p3), mem_filter.2 ⟨mem_product.2 ⟨hp1, mem_product.2 ⟨hp2, hp3⟩⟩, hkeq.symm ▸ ha⟩, hkeq⟩⟩⟩)
  have hB : (Bset.card : ℝ) ≤ n * δ * ((∑ j ∈ G1, w j) * (∑ j ∈ G2, w j) * (∑ j ∈ G3, w j)) := by
    have hH (k j1 j2 j3 : ℕ) (h1 : M ≤ (cls j1).card) (h2 : M ≤ (cls j2).card) (h3 : M ≤ (cls j3).card) :
        ((Hset k j1 j2 j3).card : ℝ) ≤ δ * ((cls j1).card * (cls j2).card * (cls j3).card) := by
      have keyR : (M : ℝ) * ((Hset k j1 j2 j3).card : ℝ) ^ 4 ≤ 6 * (((cls j1).card : ℝ) * (cls j2).card * (cls j3).card) ^ 4 := by
        exact_mod_cast k222 (cls j1) (cls j2) (cls j3) (Hset k j1 j2 j3) (filter_subset ..)
          (fun _ _ _ _ _ _ a b c d => pattern hA (mem_filter.1 a).2 (mem_filter.1 b).2 (mem_filter.1 c).2 (mem_filter.1 d).2) M h1 h2 h3
      by_contra! hcon
      have hMpos : (0 : ℝ) < M := by by_contra h; rw [le_antisymm (not_lt.1 h) (Nat.cast_nonneg M)] at hM'; linarith
      have h4 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hcon (by positivity) (by norm_num : 4 ≠ 0)) hMpos
      have h6 := mul_le_mul_of_nonneg_right hM' (by positivity : (0 : ℝ) ≤ (((cls j1).card : ℝ) * (cls j2).card * (cls j3).card) ^ 4)
      have : (M : ℝ) * (δ * ((cls j1).card * (cls j2).card * (cls j3).card)) ^ 4 = M * δ ^ 4 * ((cls j1).card * (cls j2).card * (cls j3).card) ^ 4 := by ring
      linarith
    calc (Bset.card : ℝ) ≤ ∑ J ∈ G1 ×ˢ (G2 ×ˢ G3), ∑ k ∈ Ioc 0 (n / 2 ^ (J.1 + J.2.1 + J.2.2)), ((Hset k J.1 J.2.1 J.2.2).card : ℝ) := by
          exact_mod_cast card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
      _ ≤ ∑ J ∈ G1 ×ˢ (G2 ×ˢ G3), n * δ * (w J.1 * w J.2.1 * w J.2.2) := sum_le_sum fun J hJ => by
          have hJ1 := (mem_product.1 hJ).1; have hJ2 := (mem_product.1 (mem_product.1 hJ).2).1; have hJ3 := (mem_product.1 (mem_product.1 hJ).2).2
          refine (sum_le_sum fun k _ => hH k _ _ _ (hG1 _ hJ1).2.2 (hG2 _ hJ2).2.2 (hG3 _ hJ3).2.2).trans ?_
          rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
          have hdiv : ((n / 2 ^ (J.1 + J.2.1 + J.2.2) : ℕ) : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (J.1 + J.2.1 + J.2.2) := by
            have := Nat.cast_div_le (α := ℝ) (m := n) (n := 2 ^ (J.1 + J.2.1 + J.2.2)); push_cast at this; exact this
          exact (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans_eq (by unfold w; rw [pow_add, pow_add]; field_simp)
      _ = _ := by
          rw [← mul_sum]; congr 1; rw [sum_product]; simp only [sum_product]
          rw [sum_mul_sum, sum_mul]; refine (sum_congr rfl fun x _ => by rw [sum_mul]; exact sum_congr rfl fun y _ => mul_sum ..).symm
  have hexp (W : ℝ) (hW : S ≤ W) : (n : ℝ) * Real.exp (-W / 2) ≤ n * (ε / 8) :=
    mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 (by linarith)).trans hexpS) (Nat.cast_nonneg _)
  have hn' := (div_le_iff₀ hε).1 (hN.trans (by exact_mod_cast hn : (N : ℝ) ≤ n))
  have hS0 : 0 ≤ S := by positivity
  have hprod : (∑ j ∈ G1, w j) * (∑ j ∈ G2, w j) * (∑ j ∈ G3, w j) ≤ (S + 1) ^ 3 :=
    (mul_le_mul (mul_le_mul hu1 hu2 (by linarith) (by linarith)) hu3 (by linarith) (by positivity)).trans_eq (by ring)
  have hS1 : S + 1 ≠ 0 := by positivity
  have hB' : (n : ℝ) * δ * ((∑ j ∈ G1, w j) * (∑ j ∈ G2, w j) * (∑ j ∈ G3, w j)) ≤ n * (ε / 4) :=
    (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by dsimp [δ]; field_simp [hS1])
  have hcard : (A.card : ℝ) ≤ (exc G1 n).card + (exc G2 n).card + (exc G3 n).card + Bset.card := by
    exact_mod_cast (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)) _))
  linarith [exc_bound G1 n, exc_bound G2 n, exc_bound G3 n, hexp _ hl1, hexp _ hl2, hexp _ hl3]
