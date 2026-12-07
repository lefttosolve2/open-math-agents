import OMAStatements.S_oeis_a284681
import Mathlib

namespace OMA.S_oeis_a284681

private def Phi (c : ℕ → ℝ) (w : List ℕ) : ℝ := (w.map c).sum

private lemma Phi_flatMap (c : ℕ → ℝ) (κ : ℝ) (h : ∀ x ≤ 1, Phi c (sigma x) = κ * c x)
    (w : List ℕ) (hw : ∀ x ∈ w, x ≤ 1) : Phi c (w.flatMap sigma) = κ * Phi c w := by
  induction w with
  | nil => simp [Phi]
  | cons a w ih =>
    simp only [List.forall_mem_cons] at hw
    simp only [List.flatMap_cons, Phi, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [show (List.map c (sigma a)).sum = κ * c a from h a hw.1, show (List.map c (w.flatMap sigma)).sum = κ * (List.map c w).sum from ih hw.2]; ring

private def cE (β : ℝ) (x : ℕ) : ℝ := (if x = 0 then 1 else 0) - β

private lemma Phi_cE (β : ℝ) (w : List ℕ) : Phi (cE β) w = (w.count 0 : ℝ) - β * w.length := by
  induction w with
  | nil => simp [Phi]
  | cons a w ih =>
    simp only [Phi, List.map_cons, List.sum_cons, List.count_cons, List.length_cons, cE] at ih ⊢
    rw [ih]; by_cases h : a = 0 <;> simp [h] <;> ring

private lemma abs_cE_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (w : List ℕ) :
    |Phi (cE β) w| ≤ w.length := by
  have : (w.count 0 : ℝ) ≤ w.length := by exact_mod_cast List.count_le_length
  rw [Phi_cE, abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (w.count 0)]

private lemma iter_succ (k : ℕ) : iter (k + 1) = (iter k).flatMap sigma := by
  simp only [iter, Function.iterate_succ_apply']

private lemma iter_le (k : ℕ) : ∀ y ∈ iter k, y ≤ 1 := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    simp only [iter_succ, List.mem_flatMap]; rintro y ⟨x, hx, hy⟩
    have := ih x hx; interval_cases x <;> simp [sigma] at hy <;> omega

private lemma iter_prefix {k K : ℕ} (hk : k ≤ K) : iter k <+: iter K := by
  have hstep : ∀ n, iter n <+: iter (n + 1) := fun n => by
    induction n with
    | zero => simp [iter_succ, iter, sigma]
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih; simp only [iter_succ] at ht ⊢
      exact ⟨t.flatMap sigma, by simp [← ht]⟩
  induction K, hk using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ K _ ih => exact ih.trans (hstep K)

private lemma iter_len (k : ℕ) : k + 1 ≤ (iter k).length := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    obtain ⟨u, hu⟩ := iter_prefix k.zero_le
    have h1 : (iter 0) = [1] := rfl
    rw [iter_succ, ← hu, h1, List.singleton_append, List.flatMap_cons, List.length_append, List.length_flatMap]
    rw [← hu, h1, List.singleton_append, List.length_cons] at ih
    have := List.length_le_sum_of_one_le (u.map fun x => (sigma x).length) (by
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      intro x hx; have := iter_le k x (by rw [← hu]; simp [hx])
      interval_cases x <;> simp [sigma])
    simp only [List.length_map] at this
    have : (sigma 1).length = 4 := by simp [sigma]
    omega

private lemma count_eq (K m : ℕ) (hm : m ≤ (iter K).length) :
    Nat.count (fun i => 1 ≤ i ∧ A284680 i = 0) (m + 1) = ((iter K).take m).count 0 := by
  induction m with
  | zero => simp [Nat.count_succ]
  | succ m ih =>
    rw [Nat.count_succ, ih (by omega)]
    have hget : ∀ {u v : List ℕ}, u <+: v → ∀ n < u.length, v.getD n 0 = u.getD n 0 := fun ⟨_, h⟩ n hn => by
      subst h; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hn]
    have hag : A284680 (m + 1) = (iter K).getD m 0 := by
      unfold A284680; simp only [Nat.add_sub_cancel]
      rcases le_total (m + 1) K with h | h
      · exact (hget (iter_prefix h) m (by have := iter_len (m + 1); omega)).symm
      · exact hget (iter_prefix h) m (by have := iter_len K; omega)
    have hlt : m < (iter K).length := by omega
    rw [List.take_succ, List.getElem?_eq_getElem hlt, List.count_append]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hag
    by_cases hx : (iter K)[m] = 0 <;> simp [hag, hx]

private lemma take_flatMap (w : List ℕ) (m : ℕ) (hm : m ≤ (w.flatMap sigma).length) :
    ∃ j x r, j ≤ w.length ∧ (w.flatMap sigma).take m = (w.take j).flatMap sigma ++ (sigma x).take r := by
  induction w generalizing m with
  | nil => simp at hm; exact ⟨0, 0, 0, by simp, by simp [hm]⟩
  | cons a w ih =>
    rw [List.flatMap_cons] at hm ⊢
    by_cases hma : m ≤ (sigma a).length
    · exact ⟨0, a, m, by simp, by simp [List.take_append_of_le_length hma]⟩
    · obtain ⟨j, x, r, hj, he⟩ := ih (m - (sigma a).length) (by rw [List.length_append] at hm; omega)
      exact ⟨j + 1, x, r, by simp; omega, by rw [List.take_append, List.take_of_length_le (by omega), he]; simp⟩

private theorem inst_tendsto :
    Filter.Tendsto (fun n : ℕ => ((a n : ℕ) : ℝ) / n) Filter.atTop (nhds ((7 + Real.sqrt 13) / 6)) := by
  classical
  set s13 := Real.sqrt 13
  have hr2 : s13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s13 := Real.sqrt_nonneg 13
  have hrl : (36 / 10 : ℝ) < s13 := by nlinarith
  have hrh : s13 < (37 / 10 : ℝ) := by nlinarith
  set β : ℝ := (7 - s13) / 6
  set μ : ℝ := (1 - s13) / 2
  set lam : ℝ := (1 + s13) / 2
  have hβ0 : 0 < β := by dsimp [β]; linarith
  have hβ1 : β ≤ 1 := by dsimp [β]; linarith
  have hμ2 : |μ| ≤ 2 := by rw [abs_le]; dsimp [μ]; constructor <;> linarith
  have h2l : (2 : ℝ) < lam := by dsimp [lam]; linarith
  have hL : ∀ x, ((sigma x).length : ℝ) ≤ 4 := fun x => by cases x <;> simp [sigma] <;> norm_num
  have hE : ∀ x ≤ 1, Phi (cE β) (sigma x) = μ * cE β x := fun x hx => by
    interval_cases x <;> simp [Phi, cE, sigma, β, μ] <;> nlinarith
  have hbound : ∀ k m, m ≤ (iter k).length → |(((iter k).take m).count 0 : ℝ) - β * m| ≤ 5 * (k + 1) * (2 : ℝ) ^ k := by
    intro k; induction k with
    | zero =>
      intro m hm; have h0 : iter 0 = [1] := rfl; rw [h0] at hm ⊢; simp only [List.length_singleton] at hm
      have h := abs_cE_le hβ0.le hβ1 ([1].take m)
      rw [Phi_cE, show ([1].take m).length = m by simp; omega] at h
      simp only [CharP.cast_eq_zero, zero_add, mul_one, pow_zero]
      linarith [show (m : ℝ) ≤ 1 by exact_mod_cast hm]
    | succ k ih =>
      intro m hm; rw [iter_succ] at hm ⊢
      obtain ⟨j, x, r, hj, he⟩ := take_flatMap _ m hm
      have hP := Phi_cE β (((iter k).flatMap sigma).take m)
      rw [List.length_take_of_le hm] at hP
      rw [← hP, he, show Phi (cE β) _ = Phi (cE β) ((iter k).take j |>.flatMap sigma) + Phi (cE β) ((sigma x).take r) by simp [Phi],
        Phi_flatMap (cE β) μ hE _ fun y hy => iter_le k y (List.mem_of_mem_take hy)]
      have h1 : |Phi (cE β) ((iter k).take j)| ≤ 5 * (k + 1) * 2 ^ k := by
        rw [Phi_cE, List.length_take_of_le hj]; exact ih j hj
      have h2 : |Phi (cE β) ((sigma x).take r)| ≤ 4 := (abs_cE_le hβ0.le hβ1 _).trans (le_trans (by simp) (hL x))
      have h0 : 0 ≤ 5 * ((k : ℝ) + 1) * 2 ^ k := by positivity
      calc _ ≤ |μ| * (5 * (k + 1) * 2 ^ k) + 4 := (abs_add_le _ _).trans (by rw [abs_mul]; gcongr)
        _ ≤ 5 * ((k + 1 : ℕ) + 1) * 2 ^ (k + 1) := by
          have h5 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
          push_cast; rw [pow_succ] at h5 ⊢
          nlinarith [mul_le_mul_of_nonneg_right hμ2 h0]
  set cψ : ℕ → ℝ := fun y => if y = 0 then 1 else lam
  have hPsi : ∀ k, Phi cψ (iter k) = lam ^ (k + 1) := by
    intro k; induction k with
    | zero => simp [iter, Phi, cψ]
    | succ k ih =>
      rw [iter_succ, Phi_flatMap cψ lam (fun x hx => by interval_cases x <;> simp [Phi, cψ, sigma, lam] <;> nlinarith) _ (iter_le k), ih, ← pow_succ']
  have hlenlow : ∀ k, lam ^ k ≤ (iter k).length := fun k => by
    have h1 : Phi cψ (iter k) ≤ lam * (iter k).length := by
      simpa [Phi, mul_comm] using List.sum_le_card_nsmul ((iter k).map cψ) lam (by
        simp only [List.forall_mem_map, cψ]; intros; split_ifs <;> linarith)
    rw [hPsi, pow_succ'] at h1; nlinarith
  have hKex : ∀ m : ℕ, ∃ K, m ≤ (iter K).length := fun m => ⟨m, by have := iter_len m; omega⟩
  have hE' : ∀ ε : ℝ, 0 < ε → ∃ M0 : ℕ, ∀ m : ℕ, M0 ≤ m →
      |((Nat.count (fun i => 1 ≤ i ∧ A284680 i = 0) (m + 1) : ℕ) : ℝ) - β * m| ≤ ε * m := by
    have hq0 : 0 ≤ (2 : ℝ) / lam := by positivity
    have hq1 : (2 : ℝ) / lam < 1 := by rw [div_lt_one (by linarith)]; exact h2l
    have hg : Filter.Tendsto (fun K : ℕ => ((K : ℝ) + 1) * 2 ^ K / lam ^ K) Filter.atTop (nhds 0) := by
      have h3 := (tendsto_self_mul_const_pow_of_lt_one hq0 hq1).add (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
      rw [add_zero] at h3; exact h3.congr fun K => by rw [div_pow]; ring
    intro ε hε
    obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.1 (hg.eventually (gt_mem_nhds (by positivity : 0 < ε / (5 * lam))))
    refine ⟨(iter K0).length + 1, fun m hm => ?_⟩
    set K := Nat.find (hKex m)
    have hKf : m ≤ (iter K).length := Nat.find_spec (hKex m)
    have hKgt : K0 < K := by
      by_contra hcon; have := (iter_prefix (not_lt.1 hcon)).length_le; omega
    obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have hmK : (iter K').length < m := not_le.1 (Nat.find_min (hKex m) (by omega))
    have hA : lam ^ K' ≤ m := (hlenlow K').trans (by exact_mod_cast hmK.le)
    have hgK := hK0 (K' + 1) (by omega)
    rw [div_lt_iff₀ (by positivity)] at hgK
    have h3 := count_eq K m hKf ▸ hbound K m hKf
    rw [hK'] at h3; push_cast at h3 hgK
    calc _ ≤ 5 * (((K' : ℝ) + 1 + 1) * 2 ^ (K' + 1)) := by linarith
      _ ≤ 5 * (ε / (5 * lam) * lam ^ (K' + 1)) := by gcongr
      _ = ε * lam ^ K' := by rw [pow_succ]; field_simp
      _ ≤ ε * m := by nlinarith
  set P : ℕ → Prop := fun i => 1 ≤ i ∧ A284680 i = 0
  have hinf : (setOf P).Infinite := fun hfin => by
    obtain ⟨M0, hM0⟩ := hE' (β / 2) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_gt (max (M0 : ℝ) (2 * ((hfin.toFinset.card : ℝ) + 1) / β))
    have h1 := abs_le.1 (hM0 m (by exact_mod_cast (le_max_left _ _).trans hm.le))
    have h3 : ((Nat.count P (m + 1) : ℕ) : ℝ) ≤ hfin.toFinset.card := by exact_mod_cast Nat.count_le_card hfin _
    have hm2 := (le_max_right _ _).trans_lt hm; rw [div_lt_iff₀ hβ0] at hm2; nlinarith [h1.1]
  have hmem := Nat.nth_mem_of_infinite hinf
  have htop : Filter.Tendsto (fun n : ℕ => Nat.nth P (n - 1)) Filter.atTop Filter.atTop :=
    (Nat.nth_strictMono hinf).tendsto_atTop.comp (Filter.tendsto_sub_atTop_nat 1)
  have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) / (Nat.nth P (n - 1) : ℝ)) Filter.atTop (nhds β) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M0, hM0⟩ := hE' (ε / 2) (by positivity)
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (htop.eventually_ge_atTop M0)
    refine ⟨max N1 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hb := hM0 _ (hN1 n ((le_max_left _ _).trans hn))
    rw [Nat.count_succ, Nat.count_nth_of_infinite hinf, if_pos (hmem (n - 1)), show n - 1 + 1 = n by omega] at hb
    have hapos : (0 : ℝ) < (Nat.nth P (n - 1) : ℝ) := by exact_mod_cast (hmem (n - 1)).1
    have hdiv : (n : ℝ) / (Nat.nth P (n - 1) : ℝ) - β = ((n : ℝ) - β * (Nat.nth P (n - 1) : ℝ)) / (Nat.nth P (n - 1) : ℝ) := by field_simp
    rw [Real.dist_eq, hdiv, abs_div, abs_of_pos hapos, div_lt_iff₀ hapos]; nlinarith [hb]
  have hlim : (7 + Real.sqrt 13) / 6 = 1 / β := by rw [eq_div_iff hβ0.ne']; dsimp [β, s13]; nlinarith
  rw [hlim]; simpa [a, P, one_div, inv_div] using h1.inv₀ hβ0.ne'

end OMA.S_oeis_a284681

theorem OMA.solution : type_of% @OMA.S_oeis_a284681.main := OMA.S_oeis_a284681.inst_tendsto
