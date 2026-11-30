import OMAStatements.S_arxiv_2611_37654
import Mathlib

/-!
arxiv-2611.37654: the collapse point of the cyclic snap on polygons (arXiv 2611.37654, Theorem 1.2,
"The dynamics of cyclic snap on polygons").

Proof outline. The snaps act on each coordinate separately, so it is enough to treat real
polygons `u : Fin (n+2) → ℝ`.
* Conserved quantity: writing `Q k u = ∑ j, u j + u (k-1) - u k`, a single snap satisfies
  `Q (k+1) (snap k u) = Q k u`; a full sweep returns to `Q 0`, and `Q 0 u` is `n+2` times the
  weighted average of the statement.
* Contraction: if all vertices lie in `[a, b]` and `p` is the last vertex, then after the sweep
  vertex `j` lies in `[a + 2^{-(j+1)} (p-a), b - 2^{-(j+1)} (b-p)]`, so all vertices lie in an
  interval of length `(1 - 2^{-(n+2)}) (b-a)`.
* The weighted average is a convex combination, hence stays in every such interval, and the
  interval lengths tend to zero geometrically.

AI-assisted (Claude). Credit @timlantin.
-/

open OMA.S_arxiv_2611_37654 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_37654.main := by
  intro n
  -- invariants along a left fold over `List.finRange`
  have foldl_inv : ∀ (N : ℕ) (α : Type) (f : α → Fin N → α) (J : ℕ → α → Prop) (v : α),
      J 0 v → (∀ (k : Fin N) (w : α), J k.val w → J (k.val + 1) (f w k)) →
      J N ((List.finRange N).foldl f v) := by
    intro N α f J v h0 hs
    have key : ∀ k, k ≤ N → J k (((List.finRange N).take k).foldl f v) := by
      intro k
      induction k with
      | zero => intro _; simpa using h0
      | succ k ih =>
        intro hk
        have hlt : k < (List.finRange N).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hlt, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, List.getElem_finRange]
        exact hs ⟨k, by omega⟩ _ (ih (by omega))
    have := key N le_rfl
    rwa [List.take_of_length_le (by simp)] at this
  -- the cyclic snap commutes with linear functionals
  have comm : ∀ (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (v : Fin (n + 2) → ℝ × ℝ) (k : ℕ) (i : Fin (n + 2)),
      f ((cyclicSnap^[k] v) i) = (cyclicSnap^[k] (fun j => f (v j))) i := by
    intro f
    have h1 : ∀ (i : Fin (n + 2)) (w : Fin (n + 2) → ℝ × ℝ),
        (fun j => f (snap i w j)) = snap i (fun j => f (w j)) := by
      intro i w
      funext j
      unfold snap
      by_cases h : j = i
      · subst h; simp; ring
      · simp [Function.update_of_ne h]
    have h2 : ∀ (l : List (Fin (n + 2))) (w : Fin (n + 2) → ℝ × ℝ),
        (fun j => f (l.foldl (fun w i => snap i w) w j))
          = l.foldl (fun w i => snap i w) (fun j => f (w j)) := by
      intro l
      induction l with
      | nil => intro w; rfl
      | cons a l ih => intro w; simp only [List.foldl_cons]; rw [ih, h1]
    have h3 : ∀ (w : Fin (n + 2) → ℝ × ℝ),
        (fun j => f (cyclicSnap w j)) = cyclicSnap (fun j => f (w j)) := fun w => h2 _ w
    intro v k
    induction k generalizing v with
    | zero => intro i; rfl
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, h3]
  have h01 : (0 : Fin (n + 2)) - 1 = Fin.last (n + 1) := by
    apply Fin.ext
    simp
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Fin (n + 2), c = fun m => ⟨m % (n + 2), Nat.mod_lt _ (by omega)⟩ :=
    ⟨_, rfl⟩
  have hc0 : c 0 = 0 := by rw [hc]; apply Fin.ext; simp
  have hN : c (n + 2) = 0 := by rw [hc]; apply Fin.ext; simp
  have hcv : ∀ k : Fin (n + 2), c k.val = k := by
    intro k; rw [hc]; apply Fin.ext; exact Nat.mod_eq_of_lt k.isLt
  have hcs : ∀ k : Fin (n + 2), c (k.val + 1) = k + 1 := by
    intro k; rw [hc]; apply Fin.ext; simp [Fin.val_add]
  -- conserved quantity
  have cons : ∀ w : Fin (n + 2) → ℝ,
      (∑ j, cyclicSnap w j) + cyclicSnap w (Fin.last (n + 1)) - cyclicSnap w 0
        = (∑ j, w j) + w (Fin.last (n + 1)) - w 0 := by
    intro w
    have hstep : ∀ (k : Fin (n + 2)) (u : Fin (n + 2) → ℝ),
        (∑ j, snap k u j) + snap k u (k + 1 - 1) - snap k u (k + 1)
          = (∑ j, u j) + u (k - 1) - u k := by
      intro k u
      have hne : k + 1 ≠ k := by simp
      unfold snap
      rw [Finset.sum_update_of_mem (Finset.mem_univ k)]
      have hs : ∑ x ∈ Finset.univ \ {k}, u x = (∑ j, u j) - u k := by
        rw [Finset.sum_sdiff_eq_sub (by simp)]; simp
      simp only [add_sub_cancel_right, Function.update_self, Function.update_of_ne hne,
        smul_eq_mul]
      rw [hs]; ring
    have h := foldl_inv (n + 2) (Fin (n + 2) → ℝ) (fun u i => snap i u)
      (fun m u => (∑ j, u j) + u (c m - 1) - u (c m)
        = (∑ j, w j) + w (Fin.last (n + 1)) - w 0) w
      (by simp only [hc0, h01])
      (by
        intro k u hu
        simp only [hcs, hcv] at hu ⊢
        rw [hstep]; exact hu)
    simp only [hN, h01] at h
    exact h
  -- contraction of the enclosing interval
  have contr : ∀ (w : Fin (n + 2) → ℝ) (a b : ℝ), (∀ j, a ≤ w j ∧ w j ≤ b) →
      ∃ a' b', (∀ j, a' ≤ cyclicSnap w j ∧ cyclicSnap w j ≤ b') ∧
        b' - a' = (1 - (1 / 2 : ℝ) ^ (n + 2)) * (b - a) := by
    intro w a b hw
    obtain ⟨p, hp⟩ : ∃ p, p = w (Fin.last (n + 1)) := ⟨_, rfl⟩
    have hpa : a ≤ p := hp ▸ (hw _).1
    have hpb : p ≤ b := hp ▸ (hw _).2
    have hinv := foldl_inv (n + 2) (Fin (n + 2) → ℝ) (fun u i => snap i u)
      (fun m u => (∀ j, a ≤ u j ∧ u j ≤ b) ∧
        (∀ j : Fin (n + 2), j.val < m →
          a + (1 / 2 : ℝ) ^ (j.val + 1) * (p - a) ≤ u j ∧
            u j ≤ b - (1 / 2 : ℝ) ^ (j.val + 1) * (b - p)) ∧
        (m ≤ n + 1 → u (Fin.last (n + 1)) = p)) w
      ⟨hw, fun j hj => absurd hj (Nat.not_lt_zero _), fun _ => hp.symm⟩ ?_
    · refine ⟨a + (1 / 2 : ℝ) ^ (n + 2) * (p - a), b - (1 / 2 : ℝ) ^ (n + 2) * (b - p),
        fun j => ?_, by ring⟩
      obtain ⟨-, h2, -⟩ := hinv
      have hj := h2 j j.isLt
      have hpow : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ (j.val + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have e1 := mul_le_mul_of_nonneg_right hpow (sub_nonneg.2 hpa)
      have e2 := mul_le_mul_of_nonneg_right hpow (sub_nonneg.2 hpb)
      constructor
      · exact le_trans (by linarith) hj.1
      · exact le_trans hj.2 (by linarith)
    · intro k u hJ
      obtain ⟨h1, h2, h3⟩ := hJ
      have hk_self : snap k u k = (u (k - 1) + u (k + 1)) / 2 := by
        unfold snap; simp; ring
      have hk_ne : ∀ j, j ≠ k → snap k u j = u j := by
        intro j hj; unfold snap; simp [Function.update_of_ne hj]
      have hb : a + (1 / 2 : ℝ) ^ (k.val + 1) * (p - a) ≤ snap k u k ∧
          snap k u k ≤ b - (1 / 2 : ℝ) ^ (k.val + 1) * (b - p) := by
        rw [hk_self]
        rcases eq_or_ne k 0 with rfl | hk0
        · have hl : u ((0 : Fin (n + 2)) - 1) = p := by rw [h01]; exact h3 (by simp)
          rw [hl]
          simp only [Fin.val_zero, zero_add, pow_one]
          constructor <;> linarith [(h1 1).1, (h1 1).2]
        · have hkv : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
          have hv : (k - 1).val = k.val - 1 := by rw [Fin.coe_sub_one, if_neg hk0]
          have hprev := h2 (k - 1) (by omega)
          rw [hv, Nat.sub_add_cancel (Nat.pos_of_ne_zero hkv)] at hprev
          rw [pow_succ]
          constructor <;> nlinarith [(h1 (k + 1)).1, (h1 (k + 1)).2, hprev.1, hprev.2]
      refine ⟨fun j => ?_, fun j hj => ?_, fun hk => ?_⟩
      · show a ≤ snap k u j ∧ snap k u j ≤ b
        by_cases hjk : j = k
        · subst hjk
          rw [hk_self]
          constructor <;> linarith [(h1 (j - 1)).1, (h1 (j - 1)).2, (h1 (j + 1)).1, (h1 (j + 1)).2]
        · rw [hk_ne j hjk]; exact h1 j
      · show a + (1 / 2 : ℝ) ^ (j.val + 1) * (p - a) ≤ snap k u j ∧
          snap k u j ≤ b - (1 / 2 : ℝ) ^ (j.val + 1) * (b - p)
        by_cases hjk : j = k
        · subst hjk; exact hb
        · rw [hk_ne j hjk]
          have : j.val ≠ k.val := fun h => hjk (Fin.ext h)
          exact h2 j (by omega)
      · show snap k u (Fin.last (n + 1)) = p
        have hne : Fin.last (n + 1) ≠ k := by
          intro h; rw [← h] at hk; simp at hk
        rw [hk_ne _ hne]
        exact h3 (by omega)
  have iter : ∀ (u : Fin (n + 2) → ℝ) (a b : ℝ), (∀ j, a ≤ u j ∧ u j ≤ b) → ∀ k : ℕ,
      ∃ a' b', (∀ j, a' ≤ cyclicSnap^[k] u j ∧ cyclicSnap^[k] u j ≤ b') ∧
        b' - a' = (1 - (1 / 2 : ℝ) ^ (n + 2)) ^ k * (b - a) := by
    intro u a b hu k
    induction k with
    | zero => exact ⟨a, b, hu, by simp⟩
    | succ k ih =>
      obtain ⟨a', b', h, hd⟩ := ih
      obtain ⟨a'', b'', h', hd'⟩ := contr _ a' b' h
      refine ⟨a'', b'', ?_, ?_⟩
      · rw [Function.iterate_succ_apply']; exact h'
      · rw [hd', hd, pow_succ]; ring
  have Qb : ∀ (w : Fin (n + 2) → ℝ) (a b : ℝ), (∀ j, a ≤ w j ∧ w j ≤ b) →
      (n + 2 : ℝ) * a ≤ (∑ j, w j) + w (Fin.last (n + 1)) - w 0 ∧
        (∑ j, w j) + w (Fin.last (n + 1)) - w 0 ≤ (n + 2 : ℝ) * b := by
    intro w a b hw
    rw [Fin.sum_univ_succ]
    have h1 : ∑ _i : Fin (n + 1), a ≤ ∑ i : Fin (n + 1), w i.succ :=
      Finset.sum_le_sum fun i _ => (hw _).1
    have h2 : ∑ i : Fin (n + 1), w i.succ ≤ ∑ _i : Fin (n + 1), b :=
      Finset.sum_le_sum fun i _ => (hw _).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
    push_cast at h1 h2
    constructor <;> linarith [(hw (Fin.last (n + 1))).1, (hw (Fin.last (n + 1))).2]
  have filt : ∀ w : Fin (n + 2) → ℝ,
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => 1 ≤ j.val ∧ j.val ≤ n), w j
        = (∑ j, w j) - w 0 - w (Fin.last (n + 1)) := by
    intro w
    have hf : Finset.univ.filter (fun j : Fin (n + 2) => 1 ≤ j.val ∧ j.val ≤ n)
        = Finset.univ \ {0, Fin.last (n + 1)} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_last]
      omega
    have h0l : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [hf, Finset.sum_sdiff_eq_sub (Finset.subset_univ _), Finset.sum_pair h0l]
    ring
  -- the real-valued theorem
  have scal : ∀ (u : Fin (n + 2) → ℝ) (i : Fin (n + 2)),
      Filter.Tendsto (fun k : ℕ => (cyclicSnap^[k] u) i) Filter.atTop
        (nhds ((2 : ℝ) / (n + 2) * u (Fin.last (n + 1)) + (1 : ℝ) / (n + 2) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => 1 ≤ j.val ∧ j.val ≤ n), u j)) := by
    intro u i
    obtain ⟨L, hL⟩ : ∃ L, L = (2 : ℝ) / (n + 2) * u (Fin.last (n + 1)) + (1 : ℝ) / (n + 2) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => 1 ≤ j.val ∧ j.val ≤ n), u j := ⟨_, rfl⟩
    rw [← hL]
    have hn : (0 : ℝ) < n + 2 := by positivity
    have hLQ : (n + 2 : ℝ) * L = (∑ j, u j) + u (Fin.last (n + 1)) - u 0 := by
      rw [hL, filt]; field_simp; ring
    have hQk : ∀ k, (∑ j, cyclicSnap^[k] u j) + cyclicSnap^[k] u (Fin.last (n + 1))
        - cyclicSnap^[k] u 0 = (∑ j, u j) + u (Fin.last (n + 1)) - u 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', cons, ih]
    obtain ⟨B, hBdef⟩ : ∃ B, B = ∑ j, |u j| := ⟨_, rfl⟩
    have hB : ∀ j, -B ≤ u j ∧ u j ≤ B := fun j =>
      abs_le.1 (hBdef ▸ Finset.single_le_sum (fun j _ => abs_nonneg (u j)) (Finset.mem_univ j))
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 1 - (1 / 2 : ℝ) ^ (n + 2) := ⟨_, rfl⟩
    have hρ0 : 0 ≤ ρ := by
      rw [hρ]; exact sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
    have hρ1 : ρ < 1 := by
      rw [hρ]; exact sub_lt_self _ (by positivity)
    have hbound : ∀ k, ‖cyclicSnap^[k] u i - L‖ ≤ ρ ^ k * (B - -B) := by
      intro k
      obtain ⟨a', b', h, hd⟩ := iter u (-B) B hB k
      have hq := Qb _ a' b' h
      rw [hQk k, ← hLQ] at hq
      have h1 : a' ≤ L := le_of_mul_le_mul_left hq.1 hn
      have h2 : L ≤ b' := le_of_mul_le_mul_left hq.2 hn
      rw [hρ, ← hd, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(h i).1, (h i).2]
    have ht : Filter.Tendsto (fun k : ℕ => ρ ^ k * (B - -B)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (B - -B)
    exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm hbound ht)
  intro v i
  rw [Prod.tendsto_iff]
  constructor
  · have e : ∀ k, (cyclicSnap^[k] v i).1 = cyclicSnap^[k] (fun j => (v j).1) i :=
      fun k => comm (LinearMap.fst ℝ ℝ ℝ) v k i
    simp only [e]
    have := scal (fun j => (v j).1) i
    convert this using 2
    simp [Prod.fst_sum]
  · have e : ∀ k, (cyclicSnap^[k] v i).2 = cyclicSnap^[k] (fun j => (v j).2) i :=
      fun k => comm (LinearMap.snd ℝ ℝ ℝ) v k i
    simp only [e]
    have := scal (fun j => (v j).2) i
    convert this using 2
    simp [Prod.snd_sum]
