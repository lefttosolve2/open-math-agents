import OMAStatements.S_arxiv_2009_04977

/-!
Proof of OMA.S_arxiv_2009_04977.main.

Write `S(j) = ∑_{k ≥ j} 1/(n k)`, so `K = D + ∑_k (1/(n k)) u_k u_kᵀ` with `u_k` the indicator
of the first `k` positions and `D = diag((a)/n)`. Then `(K v)(a) = a/n v(a) +
∑_{k ≥ a} c_k P_k(v)` with partial sums `P_k(v) = ∑_{b ≤ k} v(b)`, which are explicit for the
constant vector and for `Ψ_i`. The eigenvalues `1 - j/n` (j < n) are distinct, so the `n`
eigenvectors are linearly independent; an extra eigenvalue would give `n + 1` independent
vectors in an `n`-dimensional space.
-/

namespace OMA.P_arxiv_2009_04977

open OMA.S_arxiv_2009_04977 Matrix

lemma harm_eq (m : ℕ) : ∀ n : ℕ,
    ∑ j ∈ Finset.Icc (m + 1) n, (1 / (j : ℝ)) =
      ∑ k ∈ Finset.range n, (if m ≤ k then 1 / ((k : ℝ) + 1) else 0) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    by_cases h : m ≤ n
    · rw [show Finset.Icc (m + 1) (n + 1) = insert (n + 1) (Finset.Icc (m + 1) n) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), if_pos h]
      push_cast; ring
    · have h1 : Finset.Icc (m + 1) (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      have h2 : Finset.Icc (m + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
      rw [h1, h2, if_neg h]; simp

/-- The weights `c_k = 1/(n (k+1))`. -/
noncomputable def c (n k : ℕ) : ℝ := 1 / ((n : ℝ) * ((k : ℝ) + 1))

lemma tail_eq (n m : ℕ) :
    tail n (m + 1) = ∑ k ∈ Finset.range n, (if m ≤ k then c n k else 0) := by
  rw [tail, harm_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold c
  split_ifs
  · field_simp
  · simp

lemma K_eq (n : ℕ) (a b : Fin n) :
    K n a b = (if a = b then ((a : ℕ) : ℝ) / n else 0) +
      ∑ k ∈ Finset.range n, (if (a : ℕ) ≤ k ∧ (b : ℕ) ≤ k then c n k else 0) := by
  unfold K
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, if_pos rfl, tail_eq, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [and_self]
  · rw [if_neg hab, if_neg hab, zero_add]
    have hab' : (a : ℕ) ≠ (b : ℕ) := fun h => hab (Fin.ext h)
    split_ifs with hba
    · rw [tail_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : (b : ℕ) < a := hba
      by_cases hk : (a : ℕ) ≤ k
      · rw [if_pos hk, if_pos ⟨hk, by omega⟩]
      · rw [if_neg hk, if_neg (by omega)]
    · rw [tail_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : ¬ (b : ℕ) < a := hba
      by_cases hk : (b : ℕ) ≤ k
      · rw [if_pos hk, if_pos ⟨by omega, hk⟩]
      · rw [if_neg hk, if_neg (by omega)]

/-- Partial sums of a vector. -/
noncomputable def P (n : ℕ) (v : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ b : Fin n, (if (b : ℕ) ≤ k then v b else 0)

lemma mulVec_eq (n : ℕ) (v : Fin n → ℝ) (a : Fin n) :
    (K n *ᵥ v) a = ((a : ℕ) : ℝ) / n * v a +
      ∑ k ∈ Finset.range n, (if (a : ℕ) ≤ k then c n k * P n v k else 0) := by
  simp only [mulVec, dotProduct, K_eq, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold P
  rw [Finset.mul_sum]
  split_ifs with hk
  · refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : (b : ℕ) ≤ k
    · rw [if_pos ⟨hk, hb⟩, if_pos hb]
    · rw [if_neg (fun h => hb h.2), if_neg hb]; ring
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg (fun h => hk h.1)]

lemma P_eq_range (n : ℕ) (f : ℕ → ℝ) (k : ℕ) (hk : k < n) :
    P n (fun b => f b) k = ∑ b ∈ Finset.range (k + 1), f b := by
  unfold P
  rw [Fin.sum_univ_eq_sum_range (fun b => if b ≤ k then f b else 0) n, ← Finset.sum_filter]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma count_eq (n a m : ℕ) (C : ℝ) (hm : m ≤ n) :
    ∑ k ∈ Finset.range n, (if a ≤ k ∧ k < m then C else 0) = ((m - a : ℕ) : ℝ) * C := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  have : Finset.filter (fun k => a ≤ k ∧ k < m) (Finset.range n) = Finset.Ico a m := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico]

lemma ones_eig (n : ℕ) (hn : 1 ≤ n) : K n *ᵥ (fun _ => (1 : ℝ)) = (fun _ => (1 : ℝ)) := by
  funext a
  rw [mulVec_eq]
  have hP : ∀ k ∈ Finset.range n, (if (a : ℕ) ≤ k then c n k * P n (fun _ => (1 : ℝ)) k else 0)
      = (if (a : ℕ) ≤ k ∧ k < n then 1 / (n : ℝ) else 0) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have := P_eq_range n (fun _ => (1 : ℝ)) k hk
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    rw [this]
    by_cases h : (a : ℕ) ≤ k
    · rw [if_pos h, if_pos ⟨h, hk⟩]; unfold c; push_cast; field_simp
    · rw [if_neg h, if_neg (fun h' => h h'.1)]
  rw [Finset.sum_congr rfl hP, count_eq n a n _ le_rfl]
  have ha := a.2
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub ha.le]
  field_simp
  ring

/-- `Ψ n i` as a function of the index. -/
noncomputable def psi (n i : ℕ) (b : ℕ) : ℝ :=
  if b < n - i then -1 / ((n : ℝ) - (i : ℝ)) else if b = n - i then 1 else 0

lemma psi_sum (n i : ℕ) (hi : i ≤ n - 1) (hi1 : 1 ≤ i) : ∀ k : ℕ,
    ∑ b ∈ Finset.range (k + 1), psi n i b =
      if k < n - i then -((k : ℝ) + 1) / ((n : ℝ) - (i : ℝ)) else 0 := by
  have hm : 1 ≤ n - i := by omega
  have hne : (n : ℝ) - (i : ℝ) ≠ 0 := by
    have : (i : ℝ) < n := by exact_mod_cast (show i < n by omega)
    linarith
  intro k
  induction k with
  | zero =>
    have h0 : 0 < n - i := by omega
    simp only [zero_add, Finset.sum_range_one, psi, h0, if_true]; push_cast; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold psi
    rcases lt_trichotomy (k + 1) (n - i) with h | h | h
    · have h' : k < n - i := by omega
      rw [if_pos h', if_pos h, if_pos h]; push_cast; field_simp; ring
    · have h' : k < n - i := by omega
      have h'' : ¬ k + 1 < n - i := by omega
      rw [if_pos h', if_neg h'', if_neg h'', if_pos h]
      have : ((k : ℝ) + 1) = (n : ℝ) - (i : ℝ) := by
        have h3 : ((k + 1 : ℕ) : ℝ) = ((n - i : ℕ) : ℝ) := by rw [h]
        push_cast [show i ≤ n by omega] at h3; linarith
      rw [this]; field_simp; ring
    · have h' : ¬ k < n - i := by omega
      have h'' : ¬ k + 1 < n - i := by omega
      have h3 : ¬ k + 1 = n - i := by omega
      rw [if_neg h', if_neg h'', if_neg h'', if_neg h3]; simp

lemma psi_eig (n i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ n - 1) :
    K n *ᵥ Ψ n i = (1 - (i : ℝ) / (n : ℝ)) • Ψ n i := by
  have hin : i < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmR : (0 : ℝ) < (n : ℝ) - (i : ℝ) := by
    have : (i : ℝ) < n := by exact_mod_cast hin
    linarith
  funext a
  have hΨ : Ψ n i = fun b : Fin n => psi n i b := rfl
  rw [mulVec_eq, hΨ]
  have hP : ∀ k ∈ Finset.range n,
      (if (a : ℕ) ≤ k then c n k * P n (fun b : Fin n => psi n i b) k else 0)
      = (if (a : ℕ) ≤ k ∧ k < n - i then -1 / ((n : ℝ) * ((n : ℝ) - (i : ℝ))) else 0) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [P_eq_range n (psi n i) k hk, psi_sum n i hi hi1 k]
    by_cases h : (a : ℕ) ≤ k
    · rw [if_pos h]
      by_cases h' : k < n - i
      · rw [if_pos h', if_pos ⟨h, h'⟩]; unfold c; field_simp
      · rw [if_neg h', if_neg (fun h'' => h' h''.2)]; ring
    · rw [if_neg h, if_neg (fun h' => h h'.1)]
  rw [Finset.sum_congr rfl hP, count_eq n a (n - i) _ (by omega)]
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold psi
  have hni : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := by push_cast [hin.le]; ring
  by_cases h1 : (a : ℕ) < n - i
  · rw [if_pos h1, Nat.cast_sub h1.le, hni]
    field_simp
    ring
  · by_cases h2 : (a : ℕ) = n - i
    · rw [if_neg h1, if_pos h2, show n - i - (a : ℕ) = 0 by omega]
      have : ((a : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := by rw [h2, hni]
      rw [this]; field_simp; push_cast; ring
    · rw [if_neg h1, if_neg h2, show n - i - (a : ℕ) = 0 by omega]; simp

/-- The eigenvectors indexed by `j < n`, with eigenvalue `1 - j/n`. -/
noncomputable def vecs (n : ℕ) (j : Fin n) : Fin n → ℝ :=
  if (j : ℕ) = 0 then fun _ => 1 else Ψ n j

lemma vecs_eig (n : ℕ) (hn : 1 ≤ n) (j : Fin n) :
    K n *ᵥ vecs n j = (1 - ((j : ℕ) : ℝ) / (n : ℝ)) • vecs n j := by
  unfold vecs
  split_ifs with h
  · rw [h, ones_eig n hn]; simp
  · exact psi_eig n j (by omega) (by omega)

lemma vecs_ne (n : ℕ) (j : Fin n) : vecs n j ≠ 0 := by
  unfold vecs
  split_ifs with h
  · intro h0
    have := congrFun h0 j
    simp at this
  · intro h0
    have hj := j.2
    have := congrFun h0 ⟨n - j, by omega⟩
    simp [Ψ] at this

lemma all_eig (n : ℕ) (hn : 1 ≤ n) (μ : ℝ) (v : Fin n → ℝ) (hv : v ≠ 0)
    (h : K n *ᵥ v = μ • v) : ∃ i : ℕ, i < n ∧ μ = 1 - (i : ℝ) / (n : ℝ) := by
  by_contra hcon
  push Not at hcon
  have hnR : (n : ℝ) ≠ 0 := by positivity
  let lam : Option (Fin n) → ℝ := fun o => match o with
    | none => μ
    | some j => 1 - ((j : ℕ) : ℝ) / (n : ℝ)
  let fam : Option (Fin n) → (Fin n → ℝ) := fun o => match o with
    | none => v
    | some j => vecs n j
  have hinj : Function.Injective lam := by
    intro o1 o2 h12
    rcases o1 with _ | j1 <;> rcases o2 with _ | j2
    · rfl
    · exact absurd h12 (hcon j2 j2.2)
    · exact absurd h12.symm (hcon j1 j1.2)
    · simp only [lam] at h12
      have : ((j1 : ℕ) : ℝ) = ((j2 : ℕ) : ℝ) := by
        field_simp at h12; linarith
      rw [Fin.ext (show (j1 : ℕ) = j2 by exact_mod_cast this)]
  have heig : ∀ o, Module.End.HasEigenvector (Matrix.toLin' (K n)) (lam o) (fam o) := by
    intro o
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    rcases o with _ | j
    · exact ⟨h, hv⟩
    · exact ⟨vecs_eig n hn j, vecs_ne n j⟩
  have hli := Module.End.eigenvectors_linearIndependent' _ lam hinj fam heig
  have := hli.fintype_card_le_finrank
  simp at this

end OMA.P_arxiv_2009_04977

open OMA.P_arxiv_2009_04977 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04977.main := by
  intro n hn
  refine ⟨?_, ones_eig n hn, fun i hi1 hi => psi_eig n i hi1 hi, fun μ v hv h => all_eig n hn μ v hv h⟩
  intro a b
  unfold OMA.S_arxiv_2009_04977.K OMA.S_arxiv_2009_04977.tail
  split_ifs <;> positivity
