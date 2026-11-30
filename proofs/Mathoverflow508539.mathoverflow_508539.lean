import FormalConjectures.Mathoverflow.«508539»

open Finset SimpleGraph

private def InvP (N a E V : ℝ) : Prop :=
  4 * (2 * a - N) * a * (N - a) ≤ 3 * N ^ 2 * E ∧
    12 * a ^ 2 * (N - a) ^ 2 ≤ (3 * N ^ 2 * E - 4 * (2 * a - N) * a * (N - a)) * V

private lemma inv_step {N a0 E0 V0 a1 E1 V1 E V : ℝ} (h0 : 0 ≤ a0) (h01 : a0 ≤ a1) (h1 : a1 ≤ N)
    (hV0 : 0 ≤ V0) (hV1 : 0 ≤ V1) (I0 : InvP N a0 E0 V0) (I1 : InvP N a1 E1 V1)
    (hE : E0 + E1 + (a1 - a0) ≤ E) (hV : V0 + V1 ≤ V) (hV' : V0 + (a1 - a0) ≤ V) :
    InvP (2 * N) (a0 + a1) E V := by
  obtain ⟨q0, r0⟩ := I0; obtain ⟨q1, r1⟩ := I1
  set Q0 := 3 * N ^ 2 * E0 - 4 * (2 * a0 - N) * a0 * (N - a0)
  set Q1 := 3 * N ^ 2 * E1 - 4 * (2 * a1 - N) * a1 * (N - a1)
  have hQ0 : 0 ≤ Q0 := sub_nonneg.mpr q0; have hQ1 : 0 ≤ Q1 := sub_nonneg.mpr q1
  have hd : 0 ≤ a1 - a0 := sub_nonneg.mpr h01
  have hbr : 0 ≤ N ^ 2 + 2 * (N - a0 - a1) * (a1 - a0) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) hd, mul_nonneg h0 (sub_nonneg.mpr h1), sq_nonneg (N - 2 * a0), mul_nonneg h0 hd]
  set Dh := 3 * (a1 - a0) * (N ^ 2 + 2 * (N - a0 - a1) * (a1 - a0))
  have hDh : 0 ≤ Dh := by positivity
  set Qn := 3 * (2 * N) ^ 2 * E - 4 * (2 * (a0 + a1) - 2 * N) * (a0 + a1) * (2 * N - (a0 + a1))
  have hQid : Qn = 4 * Q0 + 4 * Q1 + 4 * Dh + 12 * N ^ 2 * (E - E0 - E1 - (a1 - a0)) := by dsimp [Qn, Q0, Q1, Dh]; ring
  have hQge : 4 * (Q0 + (Q1 + Dh)) ≤ Qn := by
    have := mul_nonneg (sq_nonneg N) (show (0 : ℝ) ≤ E - E0 - E1 - (a1 - a0) by linarith); linarith
  have hQnn : 0 ≤ Qn := by linarith
  refine ⟨sub_nonneg.mp hQnn, ?_⟩
  set m := max V1 (a1 - a0)
  have hmV1 : V1 ≤ m := le_max_left _ _; have hmd : a1 - a0 ≤ m := le_max_right _ _
  have hmn : 0 ≤ m := hV1.trans hmV1
  have hVm : V0 + m ≤ V := by have : m ≤ V - V0 := max_le (by linarith) (by linarith); linarith
  set k := 12 * a0 * (N - a0); set g := 6 * (a0 + a1) * (2 * N - (a0 + a1)) - k
  have hk2 : k ^ 2 ≤ (12 * Q0) * V0 := by
    have : k ^ 2 = 12 * (12 * a0 ^ 2 * (N - a0) ^ 2) := by dsimp [k]; ring
    nlinarith only [this, r0]
  have hg2 : g ^ 2 ≤ (12 * (Q1 + Dh)) * m := by
    have hid : 144 * a1 ^ 2 * (N - a1) ^ 2 + 12 * Dh * (a1 - a0) = g ^ 2 + 36 * (a1 - a0) ^ 2 * (N - (a0 + a1)) ^ 2 := by
      dsimp [g, k, Dh]; ring
    have h2 := mul_le_mul_of_nonneg_left hmV1 hQ1; have h3 := mul_le_mul_of_nonneg_left hmd hDh
    nlinarith only [hid, r1, h2, h3, sq_nonneg ((a1 - a0) * (N - (a0 + a1)))]
  have hcs : (k + g) ^ 2 ≤ (12 * Q0 + 12 * (Q1 + Dh)) * (V0 + m) := by
    have hc : 2 * k * g ≤ (12 * Q0) * m + (12 * (Q1 + Dh)) * V0 := by
      by_contra! hlt
      have hprod := mul_le_mul hk2 hg2 (sq_nonneg g) ((sq_nonneg k).trans hk2)
      have hpos : 0 ≤ (12 * Q0) * m + (12 * (Q1 + Dh)) * V0 := by positivity
      nlinarith only [hlt, hprod, hpos, sq_nonneg ((12 * Q0) * m - (12 * (Q1 + Dh)) * V0)]
    nlinarith only [hk2, hg2, hc]
  have hkg : k + g = 6 * (a0 + a1) * (2 * N - (a0 + a1)) := by dsimp [g]; ring
  rw [hkg] at hcs
  have hfin : (4 * (Q0 + (Q1 + Dh))) * (V0 + m) ≤ Qn * V := mul_le_mul hQge hVm (by positivity) hQnn
  have e1 : (6 * (a0 + a1) * (2 * N - (a0 + a1))) ^ 2 = 3 * (12 * (a0 + a1) ^ 2 * (2 * N - (a0 + a1)) ^ 2) := by ring
  nlinarith only [hcs, hfin, e1]

private def flp {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool := Function.update x i (!x i)
private def aC {n : ℕ} (A : Finset (Fin n → Bool)) (S : Finset (Fin n)) (z : Fin n → Bool) : ℕ :=
  ∑ x ∈ A, if ∀ i, i ∉ S → x i = z i then 1 else 0
private def hC {n : ℕ} (A : Finset (Fin n → Bool)) (S : Finset (Fin n)) (x : Fin n → Bool) : ℕ :=
  ∑ i ∈ S, if flp i x ∈ A then 0 else 1
private def eC {n : ℕ} (A : Finset (Fin n → Bool)) (S : Finset (Fin n)) (z : Fin n → Bool) : ℕ :=
  ∑ x ∈ A, if ∀ i, i ∉ S → x i = z i then hC A S x else 0
private def vC {n : ℕ} (A : Finset (Fin n → Bool)) (S : Finset (Fin n)) (z : Fin n → Bool) : ℕ :=
  ∑ x ∈ A, if (∀ i, i ∉ S → x i = z i) ∧ ∃ i ∈ S, flp i x ∉ A then 1 else 0
private def wC {n : ℕ} (A : Finset (Fin n → Bool)) (S : Finset (Fin n)) (j : Fin n) (z : Fin n → Bool) : ℕ :=
  ∑ x ∈ A, if (∀ i, i ∉ S → x i = z i) ∧ flp j x ∉ A then 1 else 0

private lemma flp_flp {n : ℕ} (i : Fin n) (x : Fin n → Bool) : flp i (flp i x) = x := by
  funext k; by_cases h : k = i
  · subst h; simp [flp]
  · simp [flp, h]

private lemma adj_iff {n : ℕ} {x y : Fin n → Bool} : (hypercube n).Adj x y ↔ ∃ i, y = flp i x := by
  rw [hypercube_adj, card_eq_one]
  refine ⟨fun ⟨i, hi⟩ => ⟨i, funext fun k => ?_⟩, fun ⟨i, e⟩ => ⟨i, by
    subst e; ext k; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h : k = i
    · subst h; simp [flp]
    · simp [flp, h]⟩⟩
  have hk : x k ≠ y k ↔ k = i := by simpa using Finset.ext_iff.mp hi k
  by_cases h : k = i
  · subst h; simp only [flp, Function.update_self]; have := hk.mpr rfl; cases hx : x k <;> cases hy : y k <;> simp_all
  · simp only [flp, Function.update_of_ne h]; exact (not_not.mp fun h4 => h (hk.mp h4)).symm

private lemma inv_all {n : ℕ} (A : Finset (Fin n → Bool)) (S : Finset (Fin n)) (z : Fin n → Bool) :
    (aC A S z : ℝ) ≤ 2 ^ #S ∧ InvP (2 ^ #S) (aC A S z) (eC A S z) (vC A S z) := by
  induction S using Finset.induction_on generalizing z with
  | empty =>
    have ha : aC A ∅ z ≤ 1 := by
      rw [aC, ← card_filter]
      have hs : A.filter (fun x => ∀ i, i ∉ (∅ : Finset (Fin n)) → x i = z i) ⊆ {z} :=
        fun x hx => mem_singleton.mpr (funext fun i => (mem_filter.mp hx).2 i (notMem_empty i))
      exact (card_le_card hs).trans_eq (card_singleton z)
    have : aC A ∅ z = 0 ∨ aC A ∅ z = 1 := by omega
    rcases this with h | h <;> simp [h, eC, hC, vC, InvP]
  | insert j S hj ih =>
    have fib_ins (x : Fin n → Bool) : (∀ i, i ∉ insert j S → x i = z i) ↔ (∀ i, i ∉ S → x i = z i) ∨ (∀ i, i ∉ S → x i = flp j z i) := by
      refine ⟨fun H => ?_, fun H i hi => H.elim (fun h => h i fun hm => hi (mem_insert_of_mem hm)) fun h => ?_⟩
      · by_cases hx : x j = z j
        · exact Or.inl fun i hi => if hij : i = j then hij ▸ hx else H i (by simp [hij, hi])
        · refine Or.inr fun i hi => if hij : i = j then ?_ else by rw [flp, Function.update_of_ne hij]; exact H i (by simp [hij, hi])
          subst hij; simp only [flp, Function.update_self]; cases h1 : x i <;> cases h2 : z i <;> simp_all
      · have hij : i ≠ j := fun e => hi (e ▸ mem_insert_self _ _)
        have := h i fun hm => hi (mem_insert_of_mem hm); rwa [flp, Function.update_of_ne hij] at this
    have fib_ex (x : Fin n → Bool) : ¬((∀ i, i ∉ S → x i = z i) ∧ (∀ i, i ∉ S → x i = flp j z i)) := fun ⟨h1, h2⟩ => by
      have e1 := h1 j hj; have e2 := h2 j hj; simp only [flp, Function.update_self, e1] at e2; cases hz : z j <;> simp [hz] at e2
    have hA : aC A (insert j S) z = aC A S z + aC A S (flp j z) := by
      unfold aC; rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      have := fib_ex x; simp only [fib_ins]
      by_cases hp : ∀ i, i ∉ S → x i = z i <;> by_cases hq : ∀ i, i ∉ S → x i = flp j z i
      · exact absurd ⟨hp, hq⟩ this
      · simp [hp, hq]
      · simp [hp, hq]
      · simp [hp, hq]
    have hE : eC A (insert j S) z = eC A S z + eC A S (flp j z) + wC A S j z + wC A S j (flp j z) := by
      unfold eC wC; simp only [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      have := fib_ex x; have hci : hC A (insert j S) x = (if flp j x ∈ A then 0 else 1) + hC A S x := sum_insert hj
      simp only [fib_ins, hci]
      by_cases hp : ∀ i, i ∉ S → x i = z i <;> by_cases hq : ∀ i, i ∉ S → x i = flp j z i
      · exact absurd ⟨hp, hq⟩ this
      · by_cases ha : flp j x ∈ A <;> simp [hq, ha] <;> split_ifs <;> omega
      · by_cases ha : flp j x ∈ A <;> simp [hp, ha] <;> split_ifs <;> omega
      · simp [hp, hq]
    have hV : vC A S z + vC A S (flp j z) ≤ vC A (insert j S) z ∧
        vC A S z + wC A S j (flp j z) ≤ vC A (insert j S) z ∧
        vC A S (flp j z) + wC A S j z ≤ vC A (insert j S) z := by
      unfold vC wC; simp only [← sum_add_distrib]
      refine ⟨sum_le_sum fun x _ => ?_, sum_le_sum fun x _ => ?_, sum_le_sum fun x _ => ?_⟩ <;>
      · have := fib_ex x; simp only [fib_ins, exists_mem_insert]
        by_cases hp : ∀ i, i ∉ S → x i = z i <;> by_cases hq : ∀ i, i ∉ S → x i = flp j z i
        · exact absurd ⟨hp, hq⟩ this
        · by_cases hb : flp j x ∈ A <;> by_cases hs : ∃ i ∈ S, flp i x ∉ A <;> simp [hq, hb, hs]
        · by_cases hb : flp j x ∈ A <;> by_cases hs : ∃ i ∈ S, flp i x ∉ A <;> simp [hp, hb, hs]
        · simp [hp, hq]
    have ale (w : Fin n → Bool) : aC A S w ≤ wC A S j w + aC A S (flp j w) := by
      have h1 : aC A S w = wC A S j w + ∑ x ∈ A, if (∀ i, i ∉ S → x i = w i) ∧ flp j x ∈ A then 1 else 0 := by
        unfold aC wC; rw [← sum_add_distrib]
        exact sum_congr rfl fun x _ => by by_cases hp : ∀ i, i ∉ S → x i = w i <;> by_cases hb : flp j x ∈ A <;> simp [hp, hb]
      have h2 : (∑ x ∈ A, if (∀ i, i ∉ S → x i = w i) ∧ flp j x ∈ A then 1 else 0) ≤ aC A S (flp j w) := by
        rw [aC, ← card_filter, ← card_filter]
        refine card_le_card_of_injOn (flp j) (fun x hx => ?_) fun x _ y _ hxy => by
          have := congrArg (flp j) hxy; rwa [flp_flp, flp_flp] at this
        rw [mem_coe, mem_filter] at hx ⊢
        exact ⟨hx.2.2, fun i hi => by
          by_cases hij : i = j
          · subst hij; simp [flp, hx.2.1 i hi]
          · simp [flp, hij, hx.2.1 i hi]⟩
      omega
    have hw1 := ale z; have hw2 := ale (flp j z); rw [flp_flp] at hw2
    obtain ⟨b0, I0⟩ := ih z; obtain ⟨b1, I1⟩ := ih (flp j z)
    have hcard : ((2 : ℝ) ^ #(insert j S)) = 2 * 2 ^ #S := by rw [card_insert_of_notMem hj, pow_succ]; ring
    have hAR : (aC A (insert j S) z : ℝ) = aC A S z + aC A S (flp j z) := by exact_mod_cast hA
    rw [hcard]
    have go (a0 e0 v0 a1 e1 v1 : ℕ) (hle : a0 ≤ a1) (hb1 : (a1 : ℝ) ≤ 2 ^ #S)
        (i0 : InvP (2 ^ #S) a0 e0 v0) (i1 : InvP (2 ^ #S) a1 e1 v1)
        (hAs : (aC A (insert j S) z : ℝ) = a0 + a1) (hEs : e0 + e1 + a1 ≤ eC A (insert j S) z + a0)
        (hVs : v0 + v1 ≤ vC A (insert j S) z) (hVs' : v0 + a1 ≤ vC A (insert j S) z + a0) :
        (aC A (insert j S) z : ℝ) ≤ 2 * 2 ^ #S ∧ InvP (2 * 2 ^ #S) (aC A (insert j S) z) (eC A (insert j S) z) (vC A (insert j S) z) := by
      rw [hAs]
      have hEr : (e0 : ℝ) + e1 + ((a1 : ℝ) - a0) ≤ eC A (insert j S) z := by
        have : (e0 : ℝ) + e1 + a1 ≤ eC A (insert j S) z + a0 := (by exact_mod_cast hEs); linarith
      have hVr' : (v0 : ℝ) + ((a1 : ℝ) - a0) ≤ vC A (insert j S) z := by
        have : (v0 : ℝ) + a1 ≤ vC A (insert j S) z + a0 := (by exact_mod_cast hVs'); linarith
      exact ⟨by linarith [show (a0 : ℝ) ≤ a1 by exact_mod_cast hle],
        inv_step (Nat.cast_nonneg _) (by exact_mod_cast hle) hb1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) i0 i1 hEr (by exact_mod_cast hVs) hVr'⟩
    obtain ⟨hv1, hv2, hv3⟩ := hV
    rcases le_total (aC A S z) (aC A S (flp j z)) with hle | hle
    · exact go (aC A S z) (eC A S z) (vC A S z) (aC A S (flp j z)) (eC A S (flp j z)) (vC A S (flp j z))
        hle b1 I0 I1 hAR (by omega) hv1 (by omega)
    · exact go (aC A S (flp j z)) (eC A S (flp j z)) (vC A S (flp j z)) (aC A S z) (eC A S z) (vC A S z)
        hle b0 I1 I0 (by linarith) (by omega) (by omega) (by omega)

theorem OMA.solution : type_of% @Mathoverflow508539.mathoverflow_508539 := by
  intro n A hA hn
  obtain ⟨-, -, h2⟩ := inv_all A univ (fun _ => false)
  have ha : aC A univ (fun _ => false) = #A := by simp [aC]
  have hv : vC A univ (fun _ => false) = #((hypercube n).innerVertexBoundary A) := by
    rw [vC, ← card_filter]; congr 1; ext x; simp only [innerVertexBoundary, mem_filter, mem_univ, not_true_eq_false, false_imp_iff, implies_true, true_and, adj_iff]
    exact ⟨fun ⟨hx, i, hi⟩ => ⟨hx, flp i x, hi, i, rfl⟩, fun ⟨hx, _, hw, i, e⟩ => ⟨hx, i, e ▸ hw⟩⟩
  have he : eC A univ (fun _ => false) = #((hypercube n).edgeBoundary A) := by
    rw [show eC A univ (fun _ => false) = ∑ x ∈ A, hC A univ x by simp [eC],
      card_eq_sum_card_fiberwise (s := (hypercube n).edgeBoundary A) (f := Prod.fst) (t := A) fun p hp => (mem_product.mp (mem_filter.mp hp).1).1]
    refine sum_congr rfl fun x hx => ?_
    rw [show hC A univ x = #{i : Fin n | flp i x ∉ A} by rw [hC, card_filter]; exact sum_congr rfl fun i _ => by by_cases h : flp i x ∈ A <;> simp [h]]
    refine card_bij (fun i _ => (x, flp i x)) (fun i hi => by
      simp only [edgeBoundary, mem_filter, mem_product, mem_compl, and_true]; exact ⟨⟨hx, (mem_filter.mp hi).2⟩, adj_iff.mpr ⟨i, rfl⟩⟩)
      (fun i _ k _ h => by
        by_contra hne
        have h2 := congrFun (Prod.ext_iff.mp h).2 i
        simp only [flp, Function.update_self, Function.update_of_ne hne] at h2
        cases hx' : x i <;> simp [hx'] at h2)
      fun ⟨u, w⟩ hp => by
        simp only [edgeBoundary, mem_filter, mem_product, mem_compl] at hp
        obtain ⟨⟨⟨_, hw⟩, hadj⟩, rfl⟩ := hp; obtain ⟨i, rfl⟩ := adj_iff.mp hadj; exact ⟨i, by simp [hw], rfl⟩
  rw [ha, hv, he] at h2; simp only [card_univ, Fintype.card_fin] at h2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hA ⊢; rw [hA] at h2
  set E : ℝ := (#((hypercube (m + 1)).edgeBoundary A) : ℝ)
  set V : ℝ := (#((hypercube (m + 1)).innerVertexBoundary A) : ℝ)
  have key : ((4 : ℝ) ^ m) ≤ E * V := by
    rw [show (4 : ℝ) ^ m = (2 ^ m) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    push_cast at h2; rw [show (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m by rw [pow_succ]; ring] at h2
    exact le_of_mul_le_mul_left (by nlinarith [h2] : (12 : ℝ) * (2 ^ m) ^ 2 * (2 ^ m) ^ 2 ≤ 12 * (2 ^ m) ^ 2 * (E * V)) (by positivity)
  dsimp [E, V] at key; exact_mod_cast key
