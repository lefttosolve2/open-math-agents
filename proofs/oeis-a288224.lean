import OMAStatements.S_oeis_a288224
open OMA.S_oeis_a288224 Filter Topology
namespace S

lemma step_cut (u w : List ℕ) : step (u ++ 1 :: 0 :: w) = step (u ++ [1, 0]) ++ step w := by
  induction u using step.induct with
  | case3 x l h1 h2 ih =>
    rcases l with _ | ⟨_ | _ | y, l⟩ <;> rcases x with _ | _ | x <;> simp_all [step]
  | _ => simp_all [step]

def tok (j : ℕ) : List ℕ := List.replicate j 0 ++ [1, 0]
def flat (s : List ℕ) : List ℕ := s.flatMap tok
def tauT : ℕ → List ℕ
  | 0 => [1] | 1 => [2] | 2 => [0, 3] | 3 => [0, 4] | _ => [0, 2, 3]
def tau (s : List ℕ) : List ℕ := s.flatMap tauT
def Valid (s : List ℕ) : Prop := ∀ k ∈ s, k ≤ 4

lemma flat_cons k s : flat (k :: s) = tok k ++ flat s := rfl
lemma flat_append u v : flat (u ++ v) = flat u ++ flat v := List.flatMap_append
lemma flat_single k : flat [k] = tok k := List.append_nil _
lemma tau_cons k s : tau (k :: s) = tauT k ++ tau s := rfl
lemma tau_append u v : tau (u ++ v) = tau u ++ tau v := List.flatMap_append
lemma tau_single k : tau [k] = tauT k := List.append_nil _
lemma tauT_valid k : Valid (tauT k) := by
  rcases k with _ | _ | _ | _ | k <;> simp [Valid, tauT]
lemma tau_valid s : Valid (tau s) := fun x hx => by
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hx
  exact tauT_valid k x hk
lemma valid_cons {k s} (h : Valid (k :: s)) : k ≤ 4 ∧ Valid s := List.forall_mem_cons.1 h
lemma valid_single {x} (hx : x ≤ 4) : Valid [x] := by simp [Valid, hx]

lemma step_tok_app k w : step (tok k ++ w) = step (tok k) ++ step w := by
  simpa [tok] using step_cut (List.replicate k 0) w
lemma step_flat_append s w : step (flat s ++ w) = step (flat s) ++ step w := by
  induction s with
  | nil => rfl
  | cons k s ih => simp [flat_cons, step_tok_app, ih]
lemma step_tok k (hk : k ≤ 4) : step (tok k) = flat (tauT k) := by interval_cases k <;> rfl
lemma step_flat s (hs : Valid s) : step (flat s) = flat (tau s) := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := valid_cons hs
    rw [flat_cons, step_tok_app, ih hs', step_tok k hk, tau_cons, flat_append]

lemma tauIter_append n u v : tau^[n] (u ++ v) = tau^[n] u ++ tau^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply, tau_append, ih]
lemma tauIter_valid n s (hs : Valid s) : Valid (tau^[n] s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih => exact ih _ (tau_valid s)
lemma tauIter_nil n : tau^[n] [] = [] := Function.iterate_fixed rfl n

def X : ℕ → List ℕ
  | 0 => []
  | n + 1 => tau (X n) ++ [0]

lemma X_valid n : Valid (X n) := by
  induction n with
  | zero => simp [X, Valid]
  | succ n ih =>
    intro x hx
    simp only [X, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    exacts [tau_valid _ x hx, by norm_num]

lemma iter_eq n : iter n = flat (X n) ++ [0, 0] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter, ih, step_flat_append, step_flat _ (X_valid n), X, flat_append, List.append_assoc]
    rfl

lemma X_succ n : X (n + 1) = tau^[n] [0] ++ X n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [X, ih]
    rw [tau_append, Function.iterate_succ_apply', List.append_assoc]
    rfl

lemma iter_first n : flat (tau^[n] [0]) <+: iter (n + 1) := by
  rw [iter_eq, X_succ, flat_append, List.append_assoc]
  exact List.prefix_append _ _

def Q (m : ℕ) : List ℕ := flat (tau^[3 * m] [1])

lemma Q_succ m : Q (m + 1) = Q m ++ flat (tau^[3 * m] [0, 4]) := by
  unfold Q
  rw [show 3 * (m + 1) = 3 * m + 3 by ring, Function.iterate_add_apply,
    show tau^[3] [1] = [1] ++ [0, 4] from rfl, tauIter_append, flat_append]

lemma Q_prefix {m n} (h : m ≤ n) : Q m <+: Q n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans ⟨_, (Q_succ n).symm⟩

lemma tauIter_ne_nil n : ∀ s : List ℕ, s ≠ [] → tau^[n] s ≠ [] := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro s hs
    refine ih _ ?_
    rcases s with _ | ⟨k, s⟩
    · exact (hs rfl).elim
    · rw [tau_cons]
      rcases k with _ | _ | _ | _ | k <;> simp [tauT]

lemma Q_length m : m + 1 ≤ (Q m).length := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Q_succ, List.length_append]
    have := tauIter_ne_nil (3 * m) [0, 4] (by simp)
    rcases h : tau^[3 * m] [0, 4] with _ | ⟨k, s⟩
    · exact absurd h this
    · simp [flat_cons, tok]
      omega

lemma stable m k (h : m ≤ k + 1) : Q m <+: iter (3 * (k + 1) + 2) :=
  (Q_prefix h).trans (iter_first (3 * (k + 1) + 1))

lemma getD_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

lemma W_eq m i (hi : i < (Q m).length) : W i = (Q m).getD i 0 := by
  have hi' : i < (Q (i + 1)).length := by have := Q_length (i + 1); omega
  unfold W
  rw [← getD_prefix (stable (i + 1) i le_rfl) hi']
  rcases le_total (i + 1) m with h | h
  · exact getD_prefix (Q_prefix h) hi'
  · exact (getD_prefix (Q_prefix h) hi).symm

noncomputable def cc : ℝ := (3 + √5) / 2

lemma cc_spec : 2.618 ≤ cc ∧ cc ≤ 2.6181 ∧ cc ^ 2 - 3 * cc + 1 = 0 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have := Real.sqrt_nonneg 5
  unfold cc
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

noncomputable def g (s : List ℕ) : ℝ := s.sum + s.length - cc * s.length

lemma g_append u v : g (u ++ v) = g u + g v := by simp [g]; ring
lemma g_single k : g [k] = k + 1 - cc := by simp [g]

lemma g_k k : g (tau (tau [k])) = (2 - cc) * g (tau [k]) := by
  have := cc_spec.2.2
  rcases k with _ | _ | _ | _ | k <;> simp [g, tau, tauT] <;> nlinarith

lemma g_rec s : g (tau (tau s)) = (2 - cc) * g (tau s) := by
  induction s with
  | nil => simp [tau, g]
  | cons k s ih =>
    rw [show k :: s = [k] ++ s from rfl]
    simp only [tau_append, g_append, ih, g_k]
    ring

lemma g_decay n x : |g (tau^[n + 1] [x])| ≤ 1.48 * 0.62 ^ n := by
  obtain ⟨h1, h2, -⟩ := cc_spec
  induction n with
  | zero => rcases x with _ | _ | _ | _ | x <;> simp [g, tau, tauT, abs_le] <;> constructor <;> linarith
  | succ n ih =>
    simp only [Function.iterate_succ_apply'] at ih ⊢
    rw [g_rec, abs_mul, abs_of_neg (by linarith), neg_sub, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ cc - 2),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 2.62 - cc) (by positivity : (0 : ℝ) ≤ 0.62 ^ n)]

lemma g_dec n x (hx : x ≤ 4) : |g (tau^[n] [x])| ≤ 2.4 * 0.62 ^ n := by
  obtain ⟨h1, h2, -⟩ := cc_spec
  rcases n with _ | n
  · have : (x : ℝ) ≤ 4 := by exact_mod_cast hx
    have : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    simp [g_single, abs_le]
    constructor <;> linarith
  · have := g_decay n x
    have : (0 : ℝ) ≤ 0.62 ^ n := by positivity
    rw [pow_succ]
    linarith

lemma g_short n c (hc : ∀ x ≤ 4, |g (tau^[n] [x])| ≤ c) :
    ∀ u, Valid u → |g (tau^[n] u)| ≤ u.length * c := by
  intro u
  induction u with
  | nil => intro _; simp [tauIter_nil, g]
  | cons y u ih =>
    intro hu
    obtain ⟨hy, hu'⟩ := valid_cons hu
    rw [show y :: u = [y] ++ u from rfl, tauIter_append, g_append, List.length_append]
    have := abs_add_le (g (tau^[n] [y])) (g (tau^[n] u))
    have := hc y hy
    have := ih hu'
    push_cast
    simp only [List.length_singleton, Nat.cast_one]
    linarith

lemma tauT_length x : (tauT x).length ≤ 3 := by
  rcases x with _ | _ | _ | _ | x <;> simp [tauT]

lemma pref_split (G : List ℕ → ℝ) (hG : ∀ u v, G (u ++ v) = G u + G v) (T : List ℕ → List ℕ)
    (hT : ∀ u v, T (u ++ v) = T u ++ T v) (hn : T [] = []) (b : ℝ) (hb0 : 0 ≤ b)
    (hb : ∀ y ≤ 4, ∀ i ≤ (T [y]).length, |G ((T [y]).take i)| ≤ b) :
    ∀ ys, Valid ys → ∀ i ≤ (T ys).length,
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
    obtain ⟨hy, hv'⟩ := valid_cons hv
    have e : T (y :: ys) = T [y] ++ T ys := hT [y] ys
    rw [e] at hi ⊢
    rw [List.length_append] at hi
    rcases le_or_gt i (T [y]).length with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [List.take_append_of_le_length h]
      simpa [hn, h0] using hb y hy i h
    · obtain ⟨q, hq, hq'⟩ := ih hv' (i - (T [y]).length) (by omega)
      refine ⟨q + 1, by simp; omega, ?_⟩
      rw [List.take_append, List.take_of_length_le h.le, hG,
        show (y :: ys).take (q + 1) = [y] ++ ys.take q from rfl, hT, hG]
      convert hq' using 2
      ring

lemma pref n : ∀ x ≤ 4, ∀ i ≤ (tau^[n] [x]).length,
    |g ((tau^[n] [x]).take i)| ≤ 22 - 19 * 0.62 ^ n := by
  induction n with
  | zero =>
    intro x hx i hi
    have := g_dec 0 x hx
    simp at hi
    interval_cases i <;> simp [g] at this ⊢ <;> linarith
  | succ n ih =>
    intro x hx i hi
    have e : tau^[n + 1] [x] = tau^[n] (tauT x) := by rw [Function.iterate_succ_apply, tau_single]
    rw [e] at hi ⊢
    have hP : (0 : ℝ) ≤ 0.62 ^ n := by positivity
    have hP1 : (0.62 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨q, hq, hq'⟩ := pref_split g g_append (tau^[n]) (tauIter_append n) (tauIter_nil n) _
      (by linarith) ih (tauT x) (tauT_valid x) i hi
    have hv : Valid ((tauT x).take q) := fun y hy => tauT_valid x y (List.mem_of_mem_take hy)
    have hl : (((tauT x).take q).length : ℝ) ≤ 3 := by
      exact_mod_cast (List.length_take_le' q _).trans (tauT_length x)
    have h := g_short n _ (fun y hy => g_dec n y hy) _ hv
    have := mul_le_mul_of_nonneg_right hl (by positivity : (0 : ℝ) ≤ 2.4 * 0.62 ^ n)
    have := abs_sub_abs_le_abs_sub (g ((tau^[n] (tauT x)).take i)) (g (tau^[n] ((tauT x).take q)))
    rw [pow_succ]
    linarith

noncomputable def gL (L : List ℕ) : ℝ := (L.count 0 : ℝ) - cc * (L.count 1 : ℝ)

lemma gL_append u v : gL (u ++ v) = gL u + gL v := by simp [gL, List.count_append]; ring
lemma gL_tok k : gL (tok k) = g [k] := by simp [gL, g, tok, List.count_replicate]
lemma gL_flat s : gL (flat s) = g s := by
  induction s with
  | nil => simp [gL, g, flat]
  | cons k s ih =>
    rw [flat_cons, gL_append, gL_tok, ih]
    exact (g_append [k] s).symm

lemma gL_tok_take k (hk : k ≤ 4) r : |gL ((tok k).take r)| ≤ 5 := by
  obtain ⟨hc1, hc2, -⟩ := cc_spec
  have a : ∀ v, ((tok k).take r).count v ≤ (tok k).count v :=
    fun v => List.Sublist.count_le v (List.take_sublist _ _)
  have h0 : (((tok k).take r).count 0 : ℝ) ≤ 5 := by
    exact_mod_cast (a 0).trans (by simp [tok, List.count_replicate]; omega)
  have h1 : (((tok k).take r).count 1 : ℝ) ≤ 1 := by
    exact_mod_cast (a 1).trans (by simp [tok, List.count_replicate])
  have := (Nat.cast_nonneg (((tok k).take r).count 0) : (0 : ℝ) ≤ _)
  have := (Nat.cast_nonneg (((tok k).take r).count 1) : (0 : ℝ) ≤ _)
  unfold gL
  rw [abs_le]
  constructor <;> nlinarith

lemma word_prefix_bound m N (hN : N ≤ (Q m).length) : |gL ((Q m).take N)| ≤ 27 := by
  unfold Q at hN ⊢
  obtain ⟨i, hi, hi'⟩ := pref_split gL gL_append flat flat_append rfl 5 (by norm_num)
    (fun y hy i _ => by rw [flat_single]; exact gL_tok_take y hy i) _
    (tauIter_valid _ _ (valid_single (by norm_num))) N hN
  rw [gL_flat] at hi'
  have := pref (3 * m) 1 (by norm_num) i hi
  have := abs_sub_abs_le_abs_sub (gL ((flat (tau^[3 * m] [1])).take N))
    (g ((tau^[3 * m] [1]).take i))
  have : (0 : ℝ) ≤ 0.62 ^ (3 * m) := by positivity
  linarith

lemma W_le i : W i ≤ 1 := by
  have hi : i < (Q i).length := by have := Q_length i; omega
  rw [W_eq i i hi, List.getD_eq_getElem _ _ hi]
  suffices h : ∀ x ∈ Q i, x ≤ 1 from h _ (List.getElem_mem hi)
  intro x hx
  simp only [Q, flat, List.mem_flatMap, tok] at hx
  obtain ⟨k, -, hk⟩ := hx
  simp at hk
  omega

noncomputable def C (v N : ℕ) : ℕ := Nat.count (fun i => W i = v) N

lemma C_succ v N : C v (N + 1) = C v N + if W N = v then 1 else 0 := Nat.count_succ _ _

lemma counts_eq m N v (hN : N ≤ (Q m).length) : C v N = ((Q m).take N).count v := by
  induction N with
  | zero => simp [C]
  | succ N ih =>
    have hN' : N < (Q m).length := by omega
    rw [C_succ, ih (by omega), W_eq m N hN', List.getD_eq_getElem _ _ hN', List.take_add_one,
      List.getElem?_eq_getElem hN', List.count_append]
    simp [List.count_cons]

noncomputable def D (N : ℕ) : ℝ := (C 0 N : ℝ) - cc * (C 1 N : ℝ)

lemma D_bound N : |D N| ≤ 27 := by
  have hN : N ≤ (Q N).length := by have := Q_length N; omega
  have e : D N = gL ((Q N).take N) := by simp [D, gL, counts_eq N N 0 hN, counts_eq N N 1 hN]
  rw [e]
  exact word_prefix_bound N N hN

lemma O_add_Z N : C 1 N + C 0 N = N := by
  induction N with
  | zero => simp [C]
  | succ N ih =>
    simp only [C_succ]
    have := W_le N
    split_ifs <;> omega

lemma zeros_infinite : (setOf fun i => W i = 0).Infinite := by
  obtain ⟨h1, h2, -⟩ := cc_spec
  intro hf
  obtain ⟨B, hB⟩ := hf.bddAbove
  have hZ : ∀ N, C 0 N ≤ B + 1 := fun N => by
    rw [C, Nat.count_eq_card_filter_range]
    calc _ ≤ (Finset.range (B + 1)).card := Finset.card_le_card fun i hi => by
          simp at hi ⊢
          have := hB hi.2
          omega
      _ = B + 1 := by simp
  have h := D_bound (2 * B + 30)
  rw [D, abs_le] at h
  have hs : (C 1 (2 * B + 30) : ℝ) + C 0 (2 * B + 30) = 2 * B + 30 := by
    exact_mod_cast O_add_Z (2 * B + 30)
  have hz : (C 0 (2 * B + 30) : ℝ) ≤ B + 1 := by exact_mod_cast hZ (2 * B + 30)
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (Nat.cast_nonneg (C 1 (2 * B + 30)) : (0 : ℝ) ≤ _),
    (Nat.cast_nonneg B : (0 : ℝ) ≤ B), h.1]

lemma a_spec n (hn : 1 ≤ n) : C 0 (a n) = n ∧ C 1 (a n) + n = a n := by
  have h := zeros_infinite
  have h0 : C 0 (a n) = n := by
    unfold a
    rw [C_succ, if_pos (Nat.nth_mem_of_infinite h _)]
    have := Nat.count_nth_of_infinite h (n - 1)
    unfold C
    omega
  exact ⟨h0, by have := O_add_Z (a n); omega⟩

lemma D_a n (hn : 1 ≤ n) : D (a n) = n - cc * ((a n : ℝ) - n) := by
  obtain ⟨h1, h2⟩ := a_spec n hn
  rw [D, h1, eq_sub_of_add_eq (by exact_mod_cast h2 : (C 1 (a n) : ℝ) + n = a n)]

lemma chk : ∀ i < 47, (Q 2).getD i 0 = 0 →
    10000 * (i + 1) < 23819 * ((Q 2).take (i + 1)).count 0 := by decide +kernel

lemma ub n (hn : 1 ≤ n) : (a n : ℝ) < 2.3819 * n := by
  obtain ⟨h1, h2⟩ := a_spec n hn
  rcases le_or_gt (a n) 47 with h | h
  · have hW := Nat.nth_mem_of_infinite zeros_infinite (n - 1)
    have ha : a n = Nat.nth (fun i => W i = 0) (n - 1) + 1 := rfl
    set t := Nat.nth (fun i => W i = 0) (n - 1)
    have hlen : (Q 2).length = 47 := by decide +kernel
    have := chk t (by omega) (by rw [← W_eq 2 t (by omega)]; exact hW)
    rw [← counts_eq 2 (t + 1) 0 (by omega), ← ha, h1] at this
    have : (10000 : ℝ) * a n < 23819 * n := by exact_mod_cast this
    linarith
  · obtain ⟨hc1, hc2, -⟩ := cc_spec
    have hD := abs_le.1 (D_bound (a n))
    rw [D_a n hn] at hD
    have h3 : (47 : ℝ) < a n := by exact_mod_cast h
    have h4 : (n : ℝ) ≤ a n := by exact_mod_cast (by omega : n ≤ a n)
    nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 h4), hD.1]

theorem conjecture : ∃ m : ℝ, (1.38 ≤ m ∧ m < 1.39) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 1 := by
  obtain ⟨h1, h2, -⟩ := cc_spec
  have hc : 0 < cc := by linarith
  have hm : 1.3819 ≤ (1 + cc) / cc ∧ (1 + cc) / cc ≤ 1.3821 :=
    ⟨by rw [le_div_iff₀ hc]; linarith, by rw [div_le_iff₀ hc]; linarith⟩
  refine ⟨(1 + cc) / cc, ⟨by linarith [hm.1], by linarith [hm.2]⟩, ?_, fun n hn => ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (27 / cc))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hD := D_bound (a n)
    have e : (a n : ℝ) / n - (1 + cc) / cc = -(D (a n) / cc) / n := by
      rw [D_a n hn]
      field_simp
      ring
    rw [Real.norm_eq_abs, e, abs_div, abs_neg, abs_div, abs_of_pos hc, abs_of_pos hnpos]
    gcongr
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h3 : (n : ℝ) ≤ a n := by exact_mod_cast (by have := (a_spec n hn).2; omega : n ≤ a n)
    have h4 : (a n : ℝ) / n < 2.3819 := by rw [div_lt_iff₀ hn']; exact ub n hn
    have h5 : 1 ≤ (a n : ℝ) / n := by rw [le_div_iff₀ hn']; linarith
    constructor <;> linarith [hm.1, hm.2]

end S

theorem OMA.solution : type_of% @OMA.S_oeis_a288224.main := S.conjecture
