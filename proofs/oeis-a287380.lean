import OMAStatements.S_oeis_a287380
open OMA.S_oeis_a287380 Filter Topology
namespace S

lemma step_cut (u w : List ℕ) : step (u ++ 1 :: w) = step u ++ step (1 :: w) := by
  induction u using step.induct with
  | case3 x l h1 h2 ih =>
    rcases l with _ | ⟨_ | y, l⟩ <;> rcases x with _ | _ | x <;> simp_all [step]
  | _ => simp_all [step]

def tokA (k : ℕ) : List ℕ := 1 :: List.replicate k 0
def q15 (s : List ℕ) : List ℕ := s.flatMap tokA
def q19 : ℕ → List ℕ | 1 => [2] | 2 => [3, 1] | _ => [3, 2]
def q3 (s : List ℕ) : List ℕ := s.flatMap q19
def q6 (s : List ℕ) : Prop := ∀ k ∈ s, 1 ≤ k ∧ k ≤ 3

lemma q34 k : q6 (q19 k) := fun x hx => by
  rcases k with _ | _ | _ | k <;> simp [q19] at hx <;> omega
lemma q41 s : q6 (q3 s) := fun x hx => by
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hx
  exact q34 k x hk
lemma q2 {k s} (h : q6 (k :: s)) : (1 ≤ k ∧ k ≤ 3) ∧ q6 s := List.forall_mem_cons.1 h
lemma q12 : q6 [3] := by simp [q6]
lemma q15_cons k s : q15 (k :: s) = tokA k ++ q15 s := rfl
lemma q15_append u v : q15 (u ++ v) = q15 u ++ q15 v := List.flatMap_append
lemma q15_single k : q15 [k] = tokA k := List.append_nil _
lemma q3_cons k s : q3 (k :: s) = q19 k ++ q3 s := rfl
lemma q3_append u v : q3 (u ++ v) = q3 u ++ q3 v := List.flatMap_append
lemma q3_single k : q3 [k] = q19 k := List.append_nil _

lemma sapp u s : step (u ++ q15 s) = step u ++ step (q15 s) := by
  rcases s with _ | ⟨j, s⟩
  · simp [q15, step]
  · exact step_cut u _

lemma sfA s (hs : q6 s) : step (q15 s) = q15 (q3 s) := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    obtain ⟨⟨h1, h3⟩, hs'⟩ := q2 hs
    have st : step (tokA k) = q15 (q19 k) := by interval_cases k <;> rfl
    rw [q15_cons, sapp, st, ih hs', q3_cons, q15_append]

lemma q20 n u v : q3^[n] (u ++ v) = q3^[n] u ++ q3^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply, q3_append, ih]
lemma q5 n s (hs : q6 s) : q6 (q3^[n] s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih => exact ih _ (q41 s)
lemma q3nil n : q3^[n] [] = [] := Function.iterate_fixed rfl n
lemma q28 n : ∀ s : List ℕ, s ≠ [] → q3^[n] s ≠ [] := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro s hs
    refine ih _ ?_
    rcases s with _ | ⟨k, s⟩
    · exact (hs rfl).elim
    · rw [q3_cons]
      rcases k with _ | _ | _ | k <;> simp [q19]
lemma q7 n : q3^[n + 1] [3] = q3^[n] [3] ++ q3^[n] [2] := by
  rw [Function.iterate_succ_apply, show q3 [3] = [3] ++ [2] from rfl, q20]
lemma q25 n : ∃ t, q3^[n] [3] = 3 :: t := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨2 :: q3 t, by rw [Function.iterate_succ_apply', ht]; rfl⟩

lemma q50 n : iter (n + 1) = [0, 0, 1, 0] ++ q15 (q3^[n] [3]).tail := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨t, ht⟩ := q25 n
    have ts : (q3^[n + 1] [3]).tail = 2 :: q3 (q3^[n] [3]).tail := by
      rw [Function.iterate_succ_apply', ht]; rfl
    rw [show iter (n + 1 + 1) = step (iter (n + 1)) from rfl, ih, sapp,
      sfA _ fun x hx => q5 n [3] q12 x (List.tail_subset _ hx), ts, q15_cons]
    rfl

abbrev U (n : ℕ) : List ℕ := q15 (q3^[n] [3])

lemma U_succ n : U (n + 1) = U n ++ q15 (q3^[n] [2]) := by
  rw [U, U, q7, q15_append]

lemma iterU n : ∃ r, iter (n + 1) = [0, 0, 1, 0] ++ r ∧ U n = [1, 0, 0, 0] ++ r := by
  obtain ⟨t, ht⟩ := q25 n
  exact ⟨q15 t, by rw [q50, ht]; rfl, by rw [U, ht]; rfl⟩

lemma iter_len n : (iter (n + 1)).length = (U n).length := by
  obtain ⟨r, h1, h2⟩ := iterU n
  rw [h1, h2]; simp

lemma U_len n : n + 3 ≤ (U n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [U_succ, List.length_append]
    have := q28 n [2] (by simp)
    rcases h : q3^[n] [2] with _ | ⟨k, s⟩
    · exact absurd h this
    · simp [q15_cons, tokA]
      omega

lemma iter_prefix {a b} (h : a ≤ b) : iter a <+: iter b := by
  induction b, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ b _ ih =>
    refine ih.trans ?_
    cases b with
    | zero => exact ⟨[1, 0], rfl⟩
    | succ b =>
      obtain ⟨r, h1, h2⟩ := iterU b
      obtain ⟨r', h1', h2'⟩ := iterU (b + 1)
      rw [U_succ, h2, List.append_assoc] at h2'
      rw [h1, h1', ← List.append_cancel_left h2', ← List.append_assoc]
      exact List.prefix_append _ _

lemma getD_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

lemma W_eq m i (hi : i < (iter m).length) : W i = (iter m).getD i 0 := by
  have hi' : i < (iter (i + 1)).length := by have := U_len i; rw [iter_len]; omega
  unfold W
  rcases le_total (i + 1) m with h | h
  · exact getD_prefix (iter_prefix h) hi'
  · exact (getD_prefix (iter_prefix h) hi).symm

lemma q48 : ∃ x : ℝ, 1.8019 ≤ x ∧ x ≤ 1.802 ∧ x ^ 3 - x ^ 2 - 2 * x + 1 = 0 := by
  have h := intermediate_value_Icc (show (1.8019 : ℝ) ≤ 1.802 by norm_num)
    (show ContinuousOn (fun x : ℝ => x ^ 3 - x ^ 2 - 2 * x + 1) (Set.Icc 1.8019 1.802) by fun_prop)
  obtain ⟨x, ⟨h1, h2⟩, hx⟩ := h (show (0 : ℝ) ∈ _ from ⟨by norm_num, by norm_num⟩)
  exact ⟨x, h1, h2, hx⟩

noncomputable def q17 : ℝ := Classical.choose q48
lemma q13 : 1.8019 ≤ q17 ∧ q17 ≤ 1.802 ∧ q17 ^ 3 - q17 ^ 2 - 2 * q17 + 1 = 0 :=
  Classical.choose_spec q48
noncomputable def cc : ℝ := q17 ^ 2 - 1
lemma q9 : 2.24684 ≤ cc ∧ cc ≤ 2.24721 := by
  obtain ⟨h1, h2, -⟩ := q13
  unfold cc
  constructor <;> nlinarith
noncomputable def g (s : List ℕ) : ℝ := s.sum - cc * s.length
lemma q22 u v : g (u ++ v) = g u + g v := by simp [g]; ring

lemma g_k k (hk : 1 ≤ k ∧ k ≤ 3) :
    g (q3 (q3 [k])) * q17 = (1 - q17) * g (q3 [k]) * q17 + g [k] := by
  have := q13.2.2
  obtain ⟨h1, h3⟩ := hk
  interval_cases k <;> simp [g, q3, q19, cc]
  · linear_combination (-q17 - 2) * this
  · linear_combination (-2 * q17 - 3) * this
  · linear_combination (-2 * q17 - 4) * this

lemma g_rec s (hs : q6 s) : g (q3 (q3 s)) = (1 - q17) * g (q3 s) + g s / q17 := by
  have hl : q17 ≠ 0 := by linarith [q13.1]
  have key : g (q3 (q3 s)) * q17 = (1 - q17) * g (q3 s) * q17 + g s := by
    induction s with
    | nil => simp [q3, g]
    | cons k s ih =>
      obtain ⟨hk, hs'⟩ := q2 hs
      rw [show k :: s = [k] ++ s from rfl]
      simp only [q3_append, q22]
      linear_combination g_k k hk + ih hs'
  field_simp
  linear_combination key

lemma q51 : ∀ j x, 1 ≤ x → x ≤ 3 → |g (q3^[j] [x])| ≤ 1.25 * 1.25 ^ j ∧
    |g (q3^[j + 1] [x])| ≤ 1.25 * 1.25 ^ (j + 1) := by
  obtain ⟨hl1, hl2, -⟩ := q13
  obtain ⟨hc1, hc2⟩ := q9
  intro j
  induction j with
  | zero =>
    intro x h1 h3
    interval_cases x <;> refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
      simp [g, q3, q19] <;> linarith
  | succ j ih =>
    intro x h1 h3
    obtain ⟨h0, h1'⟩ := ih x h1 h3
    refine ⟨h1', ?_⟩
    have hv : q6 (q3^[j] [x]) := q5 j _ fun y hy => by simp at hy; omega
    simp only [Function.iterate_succ_apply'] at h0 h1' ⊢
    rw [g_rec _ hv]
    have hl : 0 < q17 := by linarith
    have hp : 0 ≤ (1.25 : ℝ) ^ j := by positivity
    have hA := mul_le_mul_of_nonneg_left h1' (by linarith : (0 : ℝ) ≤ q17 - 1)
    have hB : |g (q3^[j] [x])| / q17 ≤ 0.555 * (1.25 * 1.25 ^ j) :=
      (div_le_iff₀ hl).2 (by nlinarith [mul_nonneg hp (sub_nonneg.2 hl1)])
    have hC : (q17 - 1) * (1.25 * 1.25 ^ (j + 1)) ≤ 0.802 * (1.25 * 1.25 ^ (j + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc |(1 - q17) * g (q3 (q3^[j] [x])) + g (q3^[j] [x]) / q17|
        ≤ |(1 - q17) * g (q3 (q3^[j] [x]))| + |g (q3^[j] [x]) / q17| := abs_add_le _ _
      _ = (q17 - 1) * |g (q3 (q3^[j] [x]))| + |g (q3^[j] [x])| / q17 := by
        rw [abs_mul, abs_div, abs_of_pos hl, abs_of_neg (by linarith : 1 - q17 < 0), neg_sub]
      _ ≤ 1.25 * 1.25 ^ (j + 1 + 1) := by
        linarith [pow_succ (1.25 : ℝ) j, pow_succ (1.25 : ℝ) (j + 1)]

lemma g_short n c (hc : ∀ x, 1 ≤ x → x ≤ 3 → |g (q3^[n] [x])| ≤ c) :
    ∀ u, q6 u → |g (q3^[n] u)| ≤ u.length * c := by
  intro u
  induction u with
  | nil => intro _; simp [q3nil, g]
  | cons y u ih =>
    intro hu
    obtain ⟨⟨hy1, hy3⟩, hu'⟩ := q2 hu
    rw [show y :: u = [y] ++ u from rfl, q20, q22, List.length_append]
    have := abs_add_le (g (q3^[n] [y])) (g (q3^[n] u))
    have := hc y hy1 hy3
    have := ih hu'
    push_cast
    simp only [List.length_singleton, Nat.cast_one]
    linarith

lemma pref_split (G : List ℕ → ℝ) (hG : ∀ u v, G (u ++ v) = G u + G v) (T : List ℕ → List ℕ)
    (hT : ∀ u v, T (u ++ v) = T u ++ T v) (hn : T [] = []) (b : ℝ) (hb0 : 0 ≤ b)
    (hb : ∀ y, 1 ≤ y → y ≤ 3 → ∀ i ≤ (T [y]).length, |G ((T [y]).take i)| ≤ b) :
    ∀ ys, q6 ys → ∀ i ≤ (T ys).length,
      ∃ q ≤ ys.length, |G ((T ys).take i) - G (T (ys.take q))| ≤ b := by
  have h0 : G [] = 0 := by simpa using hG [] []
  intro ys
  induction ys with
  | nil =>
    intro _ i hi
    simp [hn] at hi
    subst hi
    exact ⟨0, le_rfl, by simp [hn, h0, hb0]⟩
  | cons y ys ih =>
    intro hv i hi
    obtain ⟨⟨hy1, hy3⟩, hv'⟩ := q2 hv
    have e : T (y :: ys) = T [y] ++ T ys := hT [y] ys
    rw [e] at hi ⊢
    rw [List.length_append] at hi
    rcases le_or_gt i (T [y]).length with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [List.take_append_of_le_length h]
      simpa [hn, h0] using hb y hy1 hy3 i h
    · obtain ⟨q, hq, hq'⟩ := ih hv' (i - (T [y]).length) (by omega)
      refine ⟨q + 1, by simp; omega, ?_⟩
      rw [List.take_append, List.take_of_length_le h.le, hG,
        show (y :: ys).take (q + 1) = [y] ++ ys.take q from rfl, hT, hG]
      convert hq' using 2
      ring

lemma q19_len x : (q19 x).length ≤ 2 := by rcases x with _ | _ | _ | x <;> simp [q19]

lemma pbd J : ∀ x, 1 ≤ x → x ≤ 3 → ∀ i ≤ (q3^[J] [x]).length,
    |g ((q3^[J] [x]).take i)| ≤ 10 * 1.25 ^ J := by
  induction J with
  | zero =>
    intro x h1 h3 i hi
    have := (q51 0 x h1 h3).1
    simp at hi
    interval_cases i <;> simp [g] at this ⊢ <;> linarith
  | succ J ih =>
    intro x h1 h3 i hi
    rw [show q3^[J + 1] [x] = q3^[J] (q19 x) by rw [Function.iterate_succ_apply, q3_single]]
      at hi ⊢
    obtain ⟨q, hq, hq'⟩ := pref_split g q22 (q3^[J]) (q20 J) (q3nil J) _ (by positivity) ih
      (q19 x) (q34 x) i hi
    have hv : q6 ((q19 x).take q) := fun y hy => q34 x y (List.mem_of_mem_take hy)
    have hl : (((q19 x).take q).length : ℝ) ≤ 2 := by
      exact_mod_cast (List.length_take_le' q _).trans (q19_len x)
    have h := g_short J _ (fun y h1 h3 => (q51 J y h1 h3).1) _ hv
    have := mul_le_mul_of_nonneg_right hl (by positivity : (0 : ℝ) ≤ 1.25 * 1.25 ^ J)
    have := abs_sub_abs_le_abs_sub (g ((q3^[J] (q19 x)).take i)) (g (q3^[J] ((q19 x).take q)))
    rw [pow_succ]
    linarith

noncomputable def gL (L : List ℕ) : ℝ := (L.count 0 : ℝ) - cc * (L.count 1 : ℝ)

lemma gL_append u v : gL (u ++ v) = gL u + gL v := by simp [gL, List.count_append]; ring
lemma gL_tok k : gL (tokA k) = g [k] := by simp [gL, g, tokA, List.count_replicate]
lemma gL_q15 s : gL (q15 s) = g s := by
  induction s with
  | nil => simp [gL, g, q15]
  | cons k s ih =>
    rw [q15_cons, gL_append, gL_tok, ih]
    exact (q22 [k] s).symm

lemma gL_take k (hk : k ≤ 3) r : |gL ((tokA k).take r)| ≤ 3 := by
  obtain ⟨hc1, hc2⟩ := q9
  have a : ∀ v, ((tokA k).take r).count v ≤ (tokA k).count v :=
    fun v => List.Sublist.count_le v (List.take_sublist _ _)
  have h0 : (((tokA k).take r).count 0 : ℝ) ≤ 3 := by
    exact_mod_cast (a 0).trans (by simp [tokA, List.count_replicate]; omega)
  have h1 : (((tokA k).take r).count 1 : ℝ) ≤ 1 := by
    exact_mod_cast (a 1).trans (by simp [tokA, List.count_replicate])
  have := (Nat.cast_nonneg (((tokA k).take r).count 0) : (0 : ℝ) ≤ _)
  have := (Nat.cast_nonneg (((tokA k).take r).count 1) : (0 : ℝ) ≤ _)
  unfold gL
  rw [abs_le]
  constructor <;> nlinarith

lemma wb J N (hN : N ≤ (U J).length) : |gL ((U J).take N)| ≤ 10 * 1.25 ^ J + 3 := by
  obtain ⟨i, hi, hi'⟩ := pref_split gL gL_append q15 q15_append rfl 3 (by norm_num)
    (fun y _ h3 i _ => by rw [q15_single]; exact gL_take y h3 i) _ (q5 J _ q12) N hN
  rw [gL_q15] at hi'
  have := pbd J 3 (by norm_num) le_rfl i hi
  have := abs_sub_abs_le_abs_sub (gL ((U J).take N)) (g ((q3^[J] [3]).take i))
  linarith

noncomputable def C (v N : ℕ) : ℕ := Nat.count (fun i => W i = v) N

lemma C_succ v N : C v (N + 1) = C v N + if W N = v then 1 else 0 := Nat.count_succ _ _

lemma counts_eq m N v (hN : N ≤ (iter m).length) : C v N = ((iter m).take N).count v := by
  induction N with
  | zero => simp [C]
  | succ N ih =>
    have hN' : N < (iter m).length := by omega
    rw [C_succ, ih (by omega), W_eq m N hN', List.getD_eq_getElem _ _ hN', List.take_add_one,
      List.getElem?_eq_getElem hN', List.count_append]
    simp [List.count_cons]

noncomputable def D (N : ℕ) : ℝ := (C 0 N : ℝ) - cc * (C 1 N : ℝ)

lemma D_eq m N (hN : N ≤ (iter m).length) : D N = gL ((iter m).take N) := by
  simp [D, gL, counts_eq m N 0 hN, counts_eq m N 1 hN]

lemma iter_le n : ∀ x ∈ iter (n + 1), x ≤ 1 := by
  intro x hx
  rw [q50, List.mem_append] at hx
  rcases hx with hx | hx
  · simp at hx; omega
  · simp only [q15, List.mem_flatMap] at hx
    obtain ⟨k, -, hk⟩ := hx
    simp [tokA] at hk
    omega

lemma W_le i : W i ≤ 1 := by
  have hi : i < (iter (i + 1)).length := by have := U_len i; rw [iter_len]; omega
  unfold W
  rw [List.getD_eq_getElem _ _ hi]
  exact iter_le i _ (List.getElem_mem hi)

lemma O_add_Z N : C 1 N + C 0 N = N := by
  induction N with
  | zero => simp [C]
  | succ N ih =>
    simp only [C_succ]
    have := W_le N
    split_ifs <;> omega

lemma U9 : (U 9).length = 793 := by decide +kernel

lemma cross N (h : 793 < N) :
    ∃ J, 9 ≤ J ∧ (U J).length < N ∧ N ≤ (U (J + 1)).length := by
  have key : ∀ K, 9 ≤ K → N ≤ (U K).length →
      ∃ J, 9 ≤ J ∧ (U J).length < N ∧ N ≤ (U (J + 1)).length := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base => intro hN; rw [U9] at hN; omega
    | succ K hK ih =>
      intro hN
      by_cases hh : N ≤ (U K).length
      · exact ih hh
      · exact ⟨K, hK, by omega, hN⟩
  exact key (N + 9) (by omega) (by have := U_len (N + 9); omega)

lemma swap N (h4 : 4 ≤ N) r :
    gL (([0, 0, 1, 0] ++ r).take N) = gL (([1, 0, 0, 0] ++ r).take N) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 4 := ⟨N - 4, by omega⟩
  simp [gL, List.count_cons]

lemma DU J N (h4 : 4 ≤ N) (hN : N ≤ (U J).length) : |D N| ≤ 10 * 1.25 ^ J + 3 := by
  obtain ⟨r, h1, h2⟩ := iterU J
  have e : N ≤ (iter (J + 1)).length := by rw [iter_len]; exact hN
  rw [D_eq (J + 1) N e, h1, swap N h4, ← h2]
  exact wb J N hN

noncomputable def wt (k : ℕ) : ℝ := if k = 1 then q17 - 1 else if k = 2 then q17 * (q17 - 1) else q17
noncomputable def Phi (s : List ℕ) : ℝ := (s.map wt).sum

lemma len_lb J : 5 / 3 * q17 ^ (J + 1) ≤ ((U J).length : ℝ) := by
  obtain ⟨hl1, hl2, hp⟩ := q13
  have pt s (hs : q6 s) : Phi (q3 s) = q17 * Phi s := by
    induction s with
    | nil => simp [Phi, q3]
    | cons k s ih =>
      obtain ⟨⟨h1, h3⟩, hs'⟩ := q2 hs
      simp only [q3, List.flatMap_cons, Phi, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons] at ih ⊢
      rw [ih hs', mul_add]; congr 1
      interval_cases k <;> simp [q19, wt] <;>
        first | ring1 | linear_combination (-1 : ℝ) * hp | linear_combination hp
  have pi k : Phi (q3^[k] [3]) = q17 ^ (k + 1) := by
    induction k with
    | zero => simp [Phi, wt]
    | succ k ik => rw [Function.iterate_succ_apply', pt _ (q5 k _ q12), ik, pow_succ]; ring
  have lg s (hs : q6 s) : 5 / 3 * Phi s ≤ ((q15 s).length : ℝ) := by
    induction s with
    | nil => simp [Phi, q15]
    | cons k s ih =>
      obtain ⟨⟨h1, h3⟩, hs'⟩ := q2 hs
      simp only [q15, List.flatMap_cons, List.length_append, Phi, List.map_cons,
        List.sum_cons] at ih ⊢
      push_cast
      have := ih hs'
      have hk : 5 / 3 * wt k ≤ ((tokA k).length : ℝ) := by
        interval_cases k <;> simp [wt, tokA] <;> norm_num <;> nlinarith
      linarith
  rw [← pi J]
  exact lg _ (q5 J _ q12)

lemma hpow K (hK : 10 ≤ K) : 30 * 1.25 ^ K + 18 < q17 ^ K := by
  obtain ⟨hl1, -, -⟩ := q13
  induction K, hK using Nat.le_induction with
  | base =>
    have : (1.8019 : ℝ) ^ 10 ≤ q17 ^ 10 := pow_le_pow_left₀ (by norm_num) hl1 10
    norm_num at this ⊢
    linarith
  | succ J _ ih =>
    rw [pow_succ, pow_succ]
    have h1 := mul_le_mul_of_nonneg_left hl1 (show (0 : ℝ) ≤ q17 ^ J by positivity)
    have h2 : 30 * ((1.25 : ℝ) ^ J * 1.25) = 37.5 * 1.25 ^ J := by ring
    have h3 : (30 * (1.25 : ℝ) ^ J + 18) * 1.8019 < q17 ^ J * 1.8019 :=
      mul_lt_mul_of_pos_right ih (by norm_num)
    linarith [show (0 : ℝ) ≤ 1.25 ^ J by positivity]

lemma Dlarge (N : ℕ) (h : 793 < N) :
    ∃ K, 10 ≤ K ∧ 5 / 3 * q17 ^ K < N ∧ |D N| ≤ 10 * 1.25 ^ K + 3 := by
  obtain ⟨J, hJ, h1, h2⟩ := cross N h
  refine ⟨J + 1, by omega, ?_, DU (J + 1) N (by omega) h2⟩
  have := len_lb J
  have : ((U J).length : ℝ) < N := by exact_mod_cast h1
  linarith

lemma D_sm (N : ℕ) (hN : 793 < N) : |D N| < (N : ℝ) / 5 := by
  obtain ⟨K, hK, h1, h2⟩ := Dlarge N hN
  have := hpow K hK
  linarith

lemma Dsq N (h5 : 5 ≤ N) : D N ^ 2 ≤ 12180 * N := by
  rcases le_or_gt N 793 with h | h
  · have := DU 9 N (by omega) (by rw [U9]; exact h)
    have h1 : |D N| ≤ 78 := by linarith [show (10 : ℝ) * 1.25 ^ 9 + 3 ≤ 78 by norm_num]
    have h2 : D N ^ 2 ≤ 78 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have : (5 : ℝ) ≤ N := by exact_mod_cast h5
    nlinarith
  · obtain ⟨K, hK, h1, h2⟩ := Dlarge N h
    have hD : D N ^ 2 ≤ (10 * 1.25 ^ K + 3) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hX : ((1.25 : ℝ) ^ K) ^ 2 ≤ q17 ^ K := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num; linarith [q13.1]) K
    have hX1 : (1 : ℝ) ≤ 1.25 ^ K := one_le_pow₀ (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.2 hX1) (by positivity : (0 : ℝ) ≤ 69 * 1.25 ^ K + 9)]

lemma ones_infinite : (setOf fun i => W i = 1).Infinite := by
  obtain ⟨hc1, hc2⟩ := q9
  intro hf
  obtain ⟨B, hB⟩ := hf.bddAbove
  have hO : ∀ N, C 1 N ≤ B + 1 := fun N => by
    rw [C, Nat.count_eq_card_filter_range]
    calc _ ≤ (Finset.range (B + 1)).card := Finset.card_le_card fun i hi => by
          simp at hi ⊢
          have := hB hi.2
          omega
      _ = B + 1 := by simp
  have h := D_sm (5 * B + 800) (by omega)
  rw [D, abs_lt] at h
  push_cast at h
  have hs : (C 1 (5 * B + 800) : ℝ) + C 0 (5 * B + 800) = 5 * B + 800 := by
    exact_mod_cast O_add_Z (5 * B + 800)
  have ho : (C 1 (5 * B + 800) : ℝ) ≤ B + 1 := by exact_mod_cast hO _
  nlinarith [mul_le_mul_of_nonneg_right hc2 (Nat.cast_nonneg (C 1 (5 * B + 800)) : (0 : ℝ) ≤ _),
    (Nat.cast_nonneg B : (0 : ℝ) ≤ B), h.2]

lemma a_spec n (hn : 1 ≤ n) : C 1 (a n) = n ∧ C 0 (a n) + n = a n := by
  have h := ones_infinite
  have h0 : C 1 (a n) = n := by
    unfold a
    rw [C_succ, if_pos (Nat.nth_mem_of_infinite h _)]
    have := Nat.count_nth_of_infinite h (n - 1)
    unfold C
    omega
  exact ⟨h0, by have := O_add_Z (a n); omega⟩

lemma D_a n (hn : 1 ≤ n) : D (a n) = ((a n : ℝ) - n) - cc * n := by
  obtain ⟨h1, h2⟩ := a_spec n hn
  rw [D, h1, eq_sub_of_add_eq (by exact_mod_cast h2 : (C 0 (a n) : ℝ) + n = a n)]

def chk : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | x :: l, t, o =>
    if x = 1 then decide (224721 * (o + 1) < 100000 * (t + 1) ∧
      100000 * (t + 1) < 424684 * (o + 1)) && chk l (t + 1) (o + 1) else chk l (t + 1) o

lemma chk_spec : ∀ (L : List ℕ) (t o : ℕ), chk L t o = true → ∀ i < L.length, L.getD i 0 = 1 →
    224721 * (o + (L.take (i + 1)).count 1) < 100000 * (t + i + 1) ∧
    100000 * (t + i + 1) < 424684 * (o + (L.take (i + 1)).count 1) := by
  intro L
  induction L with
  | nil => intro _ _ _ _ hi; simp at hi
  | cons x l ih =>
    intro t o h i hi hx
    by_cases h1 : x = 1
    · subst h1
      have h' : (224721 * (o + 1) < 100000 * (t + 1) ∧ 100000 * (t + 1) < 424684 * (o + 1)) ∧
          chk l (t + 1) (o + 1) = true := by simpa [chk] using h
      rcases i with _ | i
      · simpa using h'.1
      · have := ih (t + 1) (o + 1) h'.2 i (by simp at hi; omega) (by simpa using hx)
        rw [show ((1 :: l).take (i + 1 + 1)).count 1 = (l.take (i + 1)).count 1 + 1 by
          simp [List.take_succ_cons, List.count_cons]]
        constructor <;> omega
    · have h' : chk l (t + 1) o = true := by simpa [chk, h1] using h
      rcases i with _ | i
      · simp at hx; exact absurd hx h1
      · have := ih (t + 1) o h' i (by simp at hi; omega) (by simpa using hx)
        rw [show ((x :: l).take (i + 1 + 1)).count 1 = (l.take (i + 1)).count 1 by
          simp [List.take_succ_cons, List.count_cons, h1]]
        constructor <;> omega

lemma chk_iter : chk (iter 11) 0 0 = true := by decide +kernel

lemma hbd n (hn : 1 ≤ n) : -1 < 1 + cc - (a n : ℝ) / n ∧ 1 + cc - (a n : ℝ) / n < 1 := by
  obtain ⟨hc1, hc2⟩ := q9
  obtain ⟨h1, h2⟩ := a_spec n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_or_gt (a n) 793 with ha | ha
  · have hW := Nat.nth_mem_of_infinite ones_infinite (n - 1)
    have ha' : a n = Nat.nth (fun i => W i = 1) (n - 1) + 1 := rfl
    set t := Nat.nth (fun i => W i = 1) (n - 1)
    have hlen : (iter 11).length = 1431 := by decide +kernel
    have hc := chk_spec _ 0 0 chk_iter t (by omega) (by rw [← W_eq 11 t (by omega)]; exact hW)
    rw [← counts_eq 11 (t + 1) 1 (by omega), ← ha', h1] at hc
    simp only [zero_add] at hc
    have c1 : (224721 : ℝ) * n < 100000 * a n := by exact_mod_cast hc.1
    have c2 : (100000 : ℝ) * a n < 424684 * n := by exact_mod_cast hc.2
    have e1 : (a n : ℝ) / n < 4.24684 := (div_lt_iff₀ hnpos).2 (by linarith)
    have e2 : 2.24721 < (a n : ℝ) / n := (lt_div_iff₀ hnpos).2 (by linarith)
    constructor <;> linarith
  · have hD := abs_lt.1 (D_sm (a n) ha)
    rw [D_a n hn] at hD
    have hQ1 := mul_le_mul_of_nonneg_right hc1 hnpos.le
    have hQ2 := mul_le_mul_of_nonneg_right hc2 hnpos.le
    have e : 1 + cc - (a n : ℝ) / n = (n + cc * n - a n) / n := by field_simp
    rw [e]
    exact ⟨(lt_div_iff₀ hnpos).2 (by linarith [hD.1, hD.2]),
      (div_lt_iff₀ hnpos).2 (by linarith [hD.1, hD.2])⟩

end S

open S

theorem OMA.solution : type_of% @OMA.S_oeis_a287380.main := by
  obtain ⟨hc1, hc2⟩ := q9
  refine ⟨1 + cc, ⟨by linarith, by linarith⟩, ?_, hbd⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => Real.sqrt ((60900 : ℝ) / n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (tendsto_const_div_atTop_nhds_zero_nat (60900 : ℝ)).sqrt
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 5] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsq := Dsq (a n) (by have := (a_spec n (by omega)).1; have := O_add_Z (a n); omega)
  have ha5 : (a n : ℝ) ≤ 5 * n := by
    have := (div_lt_iff₀ hnpos).mp (show (a n : ℝ) / n < 4.2473 by
      linarith [(hbd n (by omega)).1])
    linarith
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  have e : (a n : ℝ) / n - (1 + cc) = D (a n) / n := by
    rw [D_a n (by omega)]; field_simp; ring
  rw [e, div_pow, div_le_div_iff₀ (by positivity) hnpos]
  nlinarith [mul_le_mul_of_nonneg_right hsq hnpos.le, mul_le_mul_of_nonneg_right ha5 hnpos.le]
