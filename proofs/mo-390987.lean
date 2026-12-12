import OMAStatements.S_mo_390987

namespace OMA.P_mo_390987

open OMA.S_mo_390987

/-! ### Section 1: Finite Sums, Matrix Algebra & `Part1` -/

private theorem finSum_zero : ∀ (m : ℕ), finSum m (fun _ => 0) = 0
  | 0 => rfl
  | m + 1 => by unfold finSum; rw [finSum_zero m]; ring

private theorem finSum_ext : ∀ {m : ℕ} {f g : Fin m → ℚ},
    (∀ i, f i = g i) → finSum m f = finSum m g
  | 0, _, _, _ => rfl
  | m + 1, _, _, h => by
    unfold finSum
    rw [finSum_ext (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨m, Nat.lt_succ_self m⟩]

private theorem finSum_add : ∀ {m : ℕ} (f g : Fin m → ℚ),
    finSum m (fun i => f i + g i) = finSum m f + finSum m g
  | 0, _, _ => by unfold finSum; ring
  | m + 1, f, g => by
    unfold finSum
    rw [finSum_add (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
                   (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
    ring

private theorem finSum_mul_left : ∀ {m : ℕ} (c : ℚ) (f : Fin m → ℚ),
    finSum m (fun i => c * f i) = c * finSum m f
  | 0, _, _ => by unfold finSum; ring
  | m + 1, c, f => by
    unfold finSum
    rw [finSum_mul_left c (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
    ring

private theorem finSum_mul_right : ∀ {m : ℕ} (f : Fin m → ℚ) (c : ℚ),
    finSum m (fun i => f i * c) = finSum m f * c
  | 0, _, _ => by unfold finSum; ring
  | m + 1, f, c => by
    unfold finSum
    rw [finSum_mul_right (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) c]
    ring

private theorem finSum_swap : ∀ {m n : ℕ} (f : Fin m → Fin n → ℚ),
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j))
  | 0, n, _ => by
    change 0 = finSum n (fun _ => 0)
    exact (finSum_zero n).symm
  | m + 1, n, f => by
    change finSum m (fun i => finSum n (fun j => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j)) +
           finSum n (fun j => f ⟨m, Nat.lt_succ_self m⟩ j) =
           finSum n (fun j => finSum m (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j) +
                              f ⟨m, Nat.lt_succ_self m⟩ j)
    rw [finSum_swap (fun i j => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j)]
    exact (finSum_add (fun j => finSum m (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j))
                      (fun j => f ⟨m, Nat.lt_succ_self m⟩ j)).symm

private theorem finSum_ite_eq : ∀ {m : ℕ} (k : Fin m) (f : Fin m → ℚ),
    finSum m (fun i => if i = k then f i else 0) = f k
  | 0, k, _ => Fin.elim0 k
  | m + 1, k, f => by
    unfold finSum
    dsimp only
    by_cases hk : k.1 = m
    · have hkm : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hk
      subst hkm
      have h0 : finSum m (fun i : Fin m =>
          if (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩
          then f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ else 0) = 0 := by
        rw [finSum_ext (fun i => by
          rw [if_neg (fun heq => by have := congrArg Fin.val heq; dsimp at this; have := i.2; omega)])]
        exact finSum_zero m
      rw [h0, if_pos rfl]; ring
    · have hkm : k.1 < m := by have := k.2; omega
      have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ k := fun heq =>
        hk (congrArg Fin.val heq).symm
      rw [if_neg hne]
      have h1 : finSum m (fun i : Fin m =>
          if (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (m + 1)) = k
          then f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ else 0) =
          finSum m (fun i : Fin m =>
          if i = ⟨k.1, hkm⟩ then f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ else 0) := by
        apply finSum_ext
        intro i
        by_cases hik : i = ⟨k.1, hkm⟩
        · have hik' : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (m + 1)) = k :=
            Fin.ext (by have := congrArg Fin.val hik; exact this)
          rw [if_pos hik', if_pos hik]
        · have hik' : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (m + 1)) ≠ k := fun heq =>
            hik (Fin.ext (by have := congrArg Fin.val heq; exact this))
          rw [if_neg hik', if_neg hik]
      rw [h1, finSum_ite_eq ⟨k.1, hkm⟩ (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]; ring

private theorem finSum_eq_zero_of_all {m : ℕ} {f : Fin m → ℚ} (h : ∀ i, f i = 0) :
    finSum m f = 0 := by
  rw [finSum_ext h]; exact finSum_zero m

private theorem exists_ne_zero_of_finSum_ne_zero : ∀ {m : ℕ} {f : Fin m → ℚ},
    finSum m f ≠ 0 → ∃ i : Fin m, f i ≠ 0
  | 0, _, h => absurd rfl h
  | m + 1, f, h => by
    unfold finSum at h
    by_cases hm : f ⟨m, Nat.lt_succ_self m⟩ = 0
    · rw [hm] at h
      have h1 : finSum m (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ≠ 0 := by
        intro hz; rw [hz] at h; exact h (by ring)
      rcases exists_ne_zero_of_finSum_ne_zero h1 with ⟨i, hi⟩
      exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, hi⟩
    · exact ⟨⟨m, Nat.lt_succ_self m⟩, hm⟩

private theorem matMul_assoc {n : ℕ} (A B C : Mat n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  calc
    finSum n (fun l => finSum n (fun k => A i k * B k l) * C l j)
        = finSum n (fun l => finSum n (fun k => (A i k * B k l) * C l j)) := by
            apply finSum_ext; intro l; exact (finSum_mul_right _ _).symm
    _ = finSum n (fun k => finSum n (fun l => (A i k * B k l) * C l j)) := finSum_swap _
    _ = finSum n (fun k => finSum n (fun l => A i k * (B k l * C l j))) := by
          apply finSum_ext; intro k; apply finSum_ext; intro l; ring
    _ = finSum n (fun k => A i k * finSum n (fun l => B k l * C l j)) := by
          apply finSum_ext; intro k; exact finSum_mul_left _ _

private theorem matMul_one {n : ℕ} (A : Mat n) : matMul A (matOne n) = A := by
  funext i j
  unfold matMul matOne
  have h : finSum n (fun k => A i k * if k = j then 1 else 0) =
      finSum n (fun k => if k = j then A i k else 0) := by
    apply finSum_ext; intro k
    by_cases hkj : k = j
    · rw [if_pos hkj, if_pos hkj]; ring
    · rw [if_neg hkj, if_neg hkj]; ring
  rw [h, finSum_ite_eq j (fun k => A i k)]

private theorem one_matMul {n : ℕ} (A : Mat n) : matMul (matOne n) A = A := by
  funext i j
  unfold matMul matOne
  have h : finSum n (fun k => (if i = k then 1 else 0) * A k j) =
      finSum n (fun k => if k = i then A k j else 0) := by
    apply finSum_ext; intro k
    by_cases hki : k = i
    · rw [if_pos hki.symm, if_pos hki]; ring
    · rw [if_neg (fun heq => hki heq.symm), if_neg hki]; ring
  rw [h, finSum_ite_eq i (fun k => A k j)]

private theorem matMul_zero {n : ℕ} (A : Mat n) :
    matMul A (fun _ _ => 0) = fun _ _ => 0 := by
  funext i j
  unfold matMul
  exact finSum_eq_zero_of_all (fun k => by ring)

private theorem zero_matMul {n : ℕ} (A : Mat n) :
    matMul (fun _ _ => 0) A = fun _ _ => 0 := by
  funext i j
  unfold matMul
  exact finSum_eq_zero_of_all (fun k => by ring)

private theorem matPow_comm_one {n : ℕ} (A : Mat n) :
    ∀ m, matMul A (matPow A m) = matMul (matPow A m) A
  | 0 => by unfold matPow; rw [matMul_one, one_matMul]
  | m + 1 => by
    unfold matPow
    rw [← matMul_assoc, matPow_comm_one A m]

private theorem matPow_zero_of_ge {n : ℕ} {A : Mat n} {d : ℕ}
    (hd : matPow A d = fun _ _ => 0) :
    ∀ m, d ≤ m → matPow A m = fun _ _ => 0
  | 0, h => by
    have hd0 : d = 0 := by omega
    subst hd0; exact hd
  | m + 1, h => by
    by_cases hdm : d ≤ m
    · unfold matPow; rw [matPow_zero_of_ge hd m hdm, zero_matMul]
    · have heq : m + 1 = d := by omega
      rw [heq]; exact hd

private theorem matPow_block_diag {n k : ℕ} (B : BlockJordan n k) :
    ∀ m (r s : Fin n), B.blk r ≠ B.blk s → matPow B.N m r s = 0
  | 0, r, s, hne => by
    unfold matPow matOne
    rw [if_neg (fun heq => hne (congrArg B.blk heq))]
  | m + 1, r, s, hne => by
    unfold matPow matMul
    apply finSum_eq_zero_of_all
    intro u
    by_cases hru : B.blk r = B.blk u
    · rw [B.N_block u s (by rw [← hru]; exact hne)]; ring
    · rw [matPow_block_diag B m r u hru]; ring

private theorem matMul_diagBlock_eval {n k : ℕ} (B : BlockJordan n k) (x : Fin k → ℚ)
    (M : Mat n) (r s : Fin n) :
    matMul M (diagBlock B x) r s =
      x (B.blk s) * (M r s + matMul M B.N r s) := by
  unfold matMul diagBlock
  have h1 : finSum n (fun u => M r u * (x (B.blk u) * (matOne n u s + B.N u s))) =
      finSum n (fun u => x (B.blk s) * (M r u * matOne n u s + M r u * B.N u s)) := by
    apply finSum_ext; intro u
    by_cases hus : B.blk u = B.blk s
    · rw [hus]; ring
    · have h1' : matOne n u s = 0 := by
        unfold matOne; rw [if_neg (fun heq => hus (congrArg B.blk heq))]
      rw [h1', B.N_block u s hus]; ring
  rw [h1, finSum_mul_left, finSum_add]
  have h2 : finSum n (fun u => M r u * matOne n u s) = M r s := by
    have := congrFun (congrFun (matMul_one M) r) s
    exact this
  rw [h2]

private theorem diagBlock_matMul_eval {n k : ℕ} (B : BlockJordan n k) (x : Fin k → ℚ)
    (M : Mat n) (r s : Fin n) :
    matMul (diagBlock B x) M r s =
      x (B.blk r) * (M r s + matMul B.N M r s) := by
  unfold matMul diagBlock
  have h1 : finSum n (fun u => x (B.blk r) * (matOne n r u + B.N r u) * M u s) =
      finSum n (fun u => x (B.blk r) * (matOne n r u * M u s + B.N r u * M u s)) := by
    apply finSum_ext; intro u; ring
  rw [h1, finSum_mul_left, finSum_add]
  have h2 : finSum n (fun u => matOne n r u * M u s) = M r s := by
    have := congrFun (congrFun (one_matMul M) r) s
    exact this
  rw [h2]

private theorem diagBlock_comm_N {n k : ℕ} (B : BlockJordan n k) (x : Fin k → ℚ) :
    matMul B.N (diagBlock B x) = matMul (diagBlock B x) B.N := by
  funext r s
  rw [matMul_diagBlock_eval, diagBlock_matMul_eval]
  by_cases hrs : B.blk r = B.blk s
  · rw [hrs]
  · rw [B.N_block r s hrs]
    have hN2 : matMul B.N B.N r s = 0 := by
      unfold matMul
      apply finSum_eq_zero_of_all
      intro u
      by_cases hru : B.blk r = B.blk u
      · rw [B.N_block u s (by rw [← hru]; exact hrs)]; ring
      · rw [B.N_block r u hru]; ring
    rw [hN2]; ring

private theorem diagBlock_comm_Npow {n k : ℕ} (B : BlockJordan n k) (x : Fin k → ℚ) :
    ∀ m, matMul (matPow B.N m) (diagBlock B x) = matMul (diagBlock B x) (matPow B.N m)
  | 0 => by unfold matPow; rw [one_matMul, matMul_one]
  | m + 1 => by
    unfold matPow
    rw [matMul_assoc, diagBlock_comm_N, ← matMul_assoc, diagBlock_comm_Npow B x m, matMul_assoc]

private theorem rat_eq_zero_of_mul_eq_zero {c v : ℚ} (hc : c ≠ 0) (h : c * v = 0) : v = 0 := by
  calc v = c⁻¹ * (c * v) := by rw [← mul_assoc, inv_mul_cancel₀ hc]; ring
    _ = 0 := by rw [h]; ring

private theorem nilp_intertwine_vanish {n k : ℕ} (B : BlockJordan n k)
    (x x' : Fin k → ℚ) (h : Mat n)
    (hh : matMul h (diagBlock B x) = matMul (diagBlock B x') h)
    (r s : Fin n) (hne : x' (B.blk r) ≠ x (B.blk s)) :
    h r s = 0 := by
  let M : ℕ → ℕ → Mat n := fun a b => matMul (matMul (matPow B.N a) h) (matPow B.N b)
  have hM_inter : ∀ a b, matMul (M a b) (diagBlock B x) = matMul (diagBlock B x') (M a b) := by
    intro a b
    dsimp only [M]
    rw [matMul_assoc, diagBlock_comm_Npow B x b, ← matMul_assoc, matMul_assoc (matPow B.N a),
        hh, ← matMul_assoc, diagBlock_comm_Npow B x' a, matMul_assoc, matMul_assoc, ← matMul_assoc (matPow B.N a)]
  have hstep : ∀ t a b, 2 * B.nilpDeg ≤ a + b + t → M a b r s = 0 := by
    intro t
    induction t with
    | zero =>
      intro a b hab
      by_cases ha : B.nilpDeg ≤ a
      · dsimp only [M]
        rw [matPow_zero_of_ge B.N_nilp a ha, zero_matMul, zero_matMul]
      · have hb : B.nilpDeg ≤ b := by omega
        dsimp only [M]
        rw [matPow_zero_of_ge B.N_nilp b hb, matMul_zero]
    | succ t ih =>
      intro a b hab
      have h1 : M (a + 1) b r s = 0 := ih (a + 1) b (by omega)
      have h2 : M a (b + 1) r s = 0 := ih a (b + 1) (by omega)
      have hev := congrFun (congrFun (hM_inter a b) r) s
      rw [matMul_diagBlock_eval, diagBlock_matMul_eval] at hev
      have hMb : matMul (M a b) B.N = M a (b + 1) := by
        change matMul (matMul (matMul (matPow B.N a) h) (matPow B.N b)) B.N =
               matMul (matMul (matPow B.N a) h) (matMul (matPow B.N b) B.N)
        rw [matMul_assoc]
      have hMa : matMul B.N (M a b) = M (a + 1) b := by
        change matMul B.N (matMul (matMul (matPow B.N a) h) (matPow B.N b)) =
               matMul (matMul (matMul (matPow B.N a) B.N) h) (matPow B.N b)
        rw [← matMul_assoc, ← matMul_assoc, matPow_comm_one B.N a]
      rw [hMb, hMa, h1, h2] at hev
      have hdiff : (x (B.blk s) - x' (B.blk r)) * M a b r s = 0 := by
        calc
          (x (B.blk s) - x' (B.blk r)) * M a b r s
              = x (B.blk s) * (M a b r s + 0) - x' (B.blk r) * (M a b r s + 0) := by ring
          _ = 0 := by rw [hev]; ring
      have hsub_ne : x (B.blk s) - x' (B.blk r) ≠ 0 := by
        intro hz
        apply hne
        calc x' (B.blk r) = x (B.blk s) - (x (B.blk s) - x' (B.blk r)) := by ring
          _ = x (B.blk s) := by rw [hz]; ring
      exact rat_eq_zero_of_mul_eq_zero hsub_ne hdiff
  have h0 := hstep (2 * B.nilpDeg) 0 0 (by omega)
  dsimp only [M] at h0
  unfold matPow at h0
  rw [one_matMul, matMul_one] at h0
  exact h0

private def findMatchAux (k : ℕ) (x' : Fin k → ℚ) (val : ℚ) :
    ∀ m, m ≤ k → Option (Fin k)
  | 0, _ => none
  | m + 1, hm =>
    if x' ⟨m, hm⟩ = val then some ⟨m, hm⟩
    else findMatchAux k x' val m (by omega)

private theorem findMatchAux_spec (k : ℕ) (x' : Fin k → ℚ) (val : ℚ) :
    ∀ m (hm : m ≤ k),
      (∀ d, findMatchAux k x' val m hm = some d → x' d = val) ∧
      (findMatchAux k x' val m hm = none → ∀ i : Fin k, i.1 < m → x' i ≠ val)
  | 0, _ => ⟨fun _ h => by simp [findMatchAux] at h, fun _ i hi => by omega⟩
  | m + 1, hm => by
    have ih := findMatchAux_spec k x' val m (by omega)
    constructor
    · intro d hd
      unfold findMatchAux at hd
      by_cases h : x' ⟨m, hm⟩ = val
      · rw [if_pos h] at hd
        cases hd
        exact h
      · rw [if_neg h] at hd
        exact ih.1 d hd
    · intro hnone i hi
      unfold findMatchAux at hnone
      by_cases h : x' ⟨m, hm⟩ = val
      · rw [if_pos h] at hnone; cases hnone
      · rw [if_neg h] at hnone
        by_cases him : i.1 < m
        · exact ih.2 hnone i him
        · have heq : i = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
          rw [heq]; exact h

private theorem constructive_perm {n k : ℕ} (B : BlockJordan n k)
    (x x' : Fin k → ℚ) (h : Mat n) (hinv : Mat n)
    (hinv_mul : matMul hinv h = matOne n)
    (hh : matMul h (diagBlock B x) = matMul (diagBlock B x') h) :
    ∃ σ : Fin k → Fin k, ∀ c, x' (σ c) = x c := by
  have hex : ∀ c : Fin k, ∃ d : Fin k, x' d = x c := by
    intro c
    rcases B.nonempty c with ⟨s, hs⟩
    have h1 : matMul hinv h s s = 1 := by
      rw [hinv_mul]; unfold matOne; rw [if_pos rfl]
    unfold matMul at h1
    have hne : finSum n (fun r => hinv s r * h r s) ≠ 0 := by
      rw [h1]; decide
    rcases exists_ne_zero_of_finSum_ne_zero hne with ⟨r, hr⟩
    have hhrs : h r s ≠ 0 := by
      intro hz; rw [hz] at hr; exact hr (by ring)
    refine ⟨B.blk r, ?_⟩
    by_cases heq : x' (B.blk r) = x (B.blk s)
    · rw [heq, hs]
    · exact absurd (nilp_intertwine_vanish B x x' h hh r s heq) hhrs
  refine ⟨fun c =>
    match hopt : findMatchAux k x' (x c) k (le_refl k) with
    | some d => d
    | none => c, ?_⟩
  intro c
  dsimp only
  have hspec := findMatchAux_spec k x' (x c) k (le_refl k)
  cases hopt : findMatchAux k x' (x c) k (le_refl k) with
  | some d => exact hspec.1 d hopt
  | none =>
    rcases hex c with ⟨d, hd⟩
    exact absurd hd (hspec.2 hopt d d.2)

private theorem part1_proof : Part1 := by
  intro n k B x x' hx hx' h hinv_ex
  have hmain : matMul h (diagBlock B x) = matMul (diagBlock B x') h ↔
      ∃ (σ σinv : Fin k → Fin k),
        (∀ c, σinv (σ c) = c) ∧
        (∀ c, σ (σinv c) = c) ∧
        (∀ c, x' (σ c) = x c) ∧
        (∀ r s, B.blk r ≠ σ (B.blk s) → h r s = 0) ∧
        matMul h B.N = matMul B.N h := by
    constructor
    · intro hh
      rcases hinv_ex with ⟨hinv, h_hi, hi_h⟩
      have hh_inv : matMul hinv (diagBlock B x') = matMul (diagBlock B x) hinv := by
        calc
          matMul hinv (diagBlock B x')
              = matMul (matMul hinv (diagBlock B x')) (matMul h hinv) := by
                  rw [h_hi, matMul_one]
          _ = matMul hinv (matMul (matMul (diagBlock B x') h) hinv) := by
                rw [matMul_assoc, matMul_assoc]
          _ = matMul hinv (matMul (matMul h (diagBlock B x)) hinv) := by rw [hh]
          _ = matMul (matMul (matMul hinv h) (diagBlock B x)) hinv := by
                rw [← matMul_assoc, ← matMul_assoc]
          _ = matMul (diagBlock B x) hinv := by rw [hi_h, one_matMul]
      rcases constructive_perm B x x' h hinv hi_h hh with ⟨σ, hσ⟩
      rcases constructive_perm B x' x hinv h h_hi hh_inv with ⟨σinv, hσinv⟩
      have hleft : ∀ c, σinv (σ c) = c := by
        intro c
        by_cases heq : σinv (σ c) = c
        · exact heq
        · exact absurd ((hσinv (σ c)).trans (hσ c)) (hx.2 _ _ heq)
      have hright : ∀ c, σ (σinv c) = c := by
        intro c
        by_cases heq : σ (σinv c) = c
        · exact heq
        · exact absurd ((hσ (σinv c)).trans (hσinv c)) (hx'.2 _ _ heq)
      have hsupp : ∀ r s, B.blk r ≠ σ (B.blk s) → h r s = 0 := by
        intro r s hne
        apply nilp_intertwine_vanish B x x' h hh r s
        rw [← hσ (B.blk s)]
        exact hx'.2 _ _ hne
      have hN : matMul h B.N = matMul B.N h := by
        funext r s
        have hev := congrFun (congrFun hh r) s
        rw [matMul_diagBlock_eval, diagBlock_matMul_eval] at hev
        by_cases hrs : B.blk r = σ (B.blk s)
        · have hx_eq : x' (B.blk r) = x (B.blk s) := by rw [hrs, hσ]
          rw [hx_eq] at hev
          have hdiff : x (B.blk s) * (matMul h B.N r s - matMul B.N h r s) = 0 := by
            calc
              x (B.blk s) * (matMul h B.N r s - matMul B.N h r s)
                  = x (B.blk s) * (h r s + matMul h B.N r s) -
                      x (B.blk s) * (h r s + matMul B.N h r s) := by ring
              _ = 0 := by rw [hev]; ring
          have hz := rat_eq_zero_of_mul_eq_zero (hx.1 (B.blk s)) hdiff
          calc matMul h B.N r s = matMul B.N h r s + (matMul h B.N r s - matMul B.N h r s) := by ring
            _ = matMul B.N h r s := by rw [hz]; ring
        · have h1 : matMul h B.N r s = 0 := by
            unfold matMul
            apply finSum_eq_zero_of_all
            intro u
            by_cases hus : B.blk u = B.blk s
            · rw [hsupp r u (by rw [hus]; exact hrs)]; ring
            · rw [B.N_block u s hus]; ring
          have h2 : matMul B.N h r s = 0 := by
            unfold matMul
            apply finSum_eq_zero_of_all
            intro u
            by_cases hru : B.blk r = B.blk u
            · rw [hsupp u s (by rw [← hru]; exact hrs)]; ring
            · rw [B.N_block r u hru]; ring
          rw [h1, h2]
      exact ⟨σ, σinv, hleft, hright, hσ, hsupp, hN⟩
    · rintro ⟨σ, _, _, _, hσ, hsupp, hN⟩
      funext r s
      rw [matMul_diagBlock_eval, diagBlock_matMul_eval, hN]
      by_cases hrs : B.blk r = σ (B.blk s)
      · rw [hrs, hσ]
      · rw [hsupp r s hrs]
        have h2 : matMul B.N h r s = 0 := by
          unfold matMul
          apply finSum_eq_zero_of_all
          intro u
          by_cases hru : B.blk r = B.blk u
          · rw [hsupp u s (by rw [← hru]; exact hrs)]; ring
          · rw [B.N_block r u hru]; ring
        rw [h2]; ring
  refine ⟨?_, hmain, ?_⟩
  · constructor
    · intro hh
      have hself : matMul h (diagBlock B x) = matMul (diagBlock B x) h := hh
      rcases hinv_ex with ⟨hinv, _, _⟩
      have hsupp : IsBlockDiag B h := by
        intro r s hne
        exact nilp_intertwine_vanish B x x h hself r s (hx.2 _ _ hne)
      have hN : matMul h B.N = matMul B.N h := by
        funext r s
        have hev := congrFun (congrFun hself r) s
        rw [matMul_diagBlock_eval, diagBlock_matMul_eval] at hev
        by_cases hrs : B.blk r = B.blk s
        · rw [hrs] at hev
          have hdiff : x (B.blk s) * (matMul h B.N r s - matMul B.N h r s) = 0 := by
            calc
              x (B.blk s) * (matMul h B.N r s - matMul B.N h r s)
                  = x (B.blk s) * (h r s + matMul h B.N r s) -
                      x (B.blk s) * (h r s + matMul B.N h r s) := by ring
              _ = 0 := by rw [hev]; ring
          have hz := rat_eq_zero_of_mul_eq_zero (hx.1 (B.blk s)) hdiff
          calc matMul h B.N r s = matMul B.N h r s + (matMul h B.N r s - matMul B.N h r s) := by ring
            _ = matMul B.N h r s := by rw [hz]; ring
        · have h1 : matMul h B.N r s = 0 := by
            unfold matMul; apply finSum_eq_zero_of_all; intro u
            by_cases hus : B.blk u = B.blk s
            · rw [hsupp r u (by rw [hus]; exact hrs)]; ring
            · rw [B.N_block u s hus]; ring
          have h2 : matMul B.N h r s = 0 := by
            unfold matMul; apply finSum_eq_zero_of_all; intro u
            by_cases hru : B.blk r = B.blk u
            · rw [hsupp u s (by rw [← hru]; exact hrs)]; ring
            · rw [B.N_block r u hru]; ring
          rw [h1, h2]
      exact ⟨hsupp, hN⟩
    · rintro ⟨hdiag, hN⟩
      funext r s
      rw [matMul_diagBlock_eval, diagBlock_matMul_eval, hN]
      by_cases hrs : B.blk r = B.blk s
      · rw [hrs]
      · rw [hdiag r s hrs]
        have h2 : matMul B.N h r s = 0 := by
          unfold matMul; apply finSum_eq_zero_of_all; intro u
          by_cases hru : B.blk r = B.blk u
          · rw [hdiag u s (by rw [← hru]; exact hrs)]; ring
          · rw [B.N_block r u hru]; ring
        rw [h2]; ring
  · intro _ σ1 σ2 h1 h2
    funext c
    by_cases heq : σ1 c = σ2 c
    · exact heq
    · exact absurd ((h1 c).trans (h2 c).symm) (hx'.2 _ _ heq)

/-! ### Section 2: `Part2` (Jordan Block Intertwiners & Centralizer Dimension Formula) -/

private theorem intertwines_toeplitzBuild (p q : ℕ) (v : Fin (min p q) → ℚ) :
    Intertwines p q (toeplitzBuild p q v) := by
  intro i j
  unfold toeplitzBuild
  by_cases hi : i.1 + 1 < p
  · rw [dif_pos hi]
    by_cases hj : 0 < j.1
    · rw [dif_pos hj]
      by_cases h1 : i.1 + 1 + q ≤ j.1 + min p q
      · have h2 : i.1 + q ≤ j.1 - 1 + min p q := by omega
        rw [dif_pos h1, dif_pos h2]
        exact congrArg v (Fin.ext (by dsimp; omega))
      · have h2 : ¬ (i.1 + q ≤ j.1 - 1 + min p q) := by omega
        rw [dif_neg h1, dif_neg h2]
    · rw [dif_neg hj]
      have h1 : ¬ (i.1 + 1 + q ≤ j.1 + min p q) := by omega
      rw [dif_neg h1]
  · rw [dif_neg hi]
    by_cases hj : 0 < j.1
    · rw [dif_pos hj]
      have h2 : ¬ (i.1 + q ≤ j.1 - 1 + min p q) := by have := i.2; omega
      rw [dif_neg h2]
    · rw [dif_neg hj]

private theorem toeplitzParam_build (p q : ℕ) (v : Fin (min p q) → ℚ) :
    toeplitzParam p q (toeplitzBuild p q v) = v := by
  funext t
  unfold toeplitzParam toeplitzBuild
  have h : 0 + q ≤ q - 1 - t.1 + min p q := by have := t.2; omega
  rw [dif_pos h]
  exact congrArg v (Fin.ext (by dsimp; have := t.2; omega))

private theorem intertwines_band (p q : ℕ) (M : Fin p → Fin q → ℚ)
    (hM : Intertwines p q M) :
    ∀ (i : Fin p) (j : Fin q), i.1 + q ≤ j.1 + min p q →
      M i j = M ⟨0, by have := i.2; omega⟩ ⟨j.1 - i.1, by have := j.2; omega⟩ := by
  have haux : ∀ (a : ℕ) (ha : a < p) (j : Fin q), a + q ≤ j.1 + min p q →
      M ⟨a, ha⟩ j = M ⟨0, by omega⟩ ⟨j.1 - a, by have := j.2; omega⟩ := by
    intro a
    induction a with
    | zero =>
      intro ha j _
      have hj : (⟨j.1 - 0, by have := j.2; omega⟩ : Fin q) = j := Fin.ext rfl
      rw [hj]
    | succ a ih =>
      intro ha j hband
      have hj0 : 0 < j.1 := by omega
      have hstep := hM ⟨a, by omega⟩ j
      rw [dif_pos ha, dif_pos hj0] at hstep
      rw [hstep, ih (by omega) ⟨j.1 - 1, by omega⟩ (by dsimp; omega)]
      exact congrArg (M ⟨0, by omega⟩) (Fin.ext (by dsimp; omega))
  intro i j hband
  exact haux i.1 i.2 j hband

private theorem intertwines_below_diag (p q : ℕ) (M : Fin p → Fin q → ℚ)
    (hM : Intertwines p q M) :
    ∀ (j : Fin q) (i : Fin p), j.1 < i.1 → M i j = 0 := by
  have haux : ∀ (b : ℕ) (hb : b < q) (i : Fin p), b < i.1 → M i ⟨b, hb⟩ = 0 := by
    intro b
    induction b with
    | zero =>
      intro hb i hi
      have hstep := hM ⟨i.1 - 1, by omega⟩ ⟨0, hb⟩
      have hi1 : i.1 - 1 + 1 < p := by have := i.2; omega
      have h0 : ¬ (0 < (⟨0, hb⟩ : Fin q).1) := by dsimp; omega
      rw [dif_pos hi1, dif_neg h0] at hstep
      have hieq : (⟨i.1 - 1 + 1, hi1⟩ : Fin p) = i := Fin.ext (by dsimp; omega)
      rw [hieq] at hstep
      exact hstep
    | succ b ih =>
      intro hb i hi
      have hstep := hM ⟨i.1 - 1, by omega⟩ ⟨b + 1, hb⟩
      have hi1 : i.1 - 1 + 1 < p := by have := i.2; omega
      have hb0 : 0 < (⟨b + 1, hb⟩ : Fin q).1 := by dsimp; omega
      rw [dif_pos hi1, dif_pos hb0] at hstep
      have hieq : (⟨i.1 - 1 + 1, hi1⟩ : Fin p) = i := Fin.ext (by dsimp; omega)
      rw [hieq] at hstep
      rw [hstep]
      exact ih (by omega) ⟨i.1 - 1, by omega⟩ (by dsimp; omega)
  intro j i hij
  exact haux j.1 j.2 i hij

private theorem intertwines_below_band (p q : ℕ) (M : Fin p → Fin q → ℚ)
    (hM : Intertwines p q M) :
    ∀ (i : Fin p) (j : Fin q), j.1 + p < i.1 + q → M i j = 0 := by
  have haux : ∀ (d : ℕ) (i : Fin p) (j : Fin q),
      p - 1 - i.1 = d → j.1 + p < i.1 + q → M i j = 0 := by
    intro d
    induction d with
    | zero =>
      intro i j hd hlt
      have hstep := hM i ⟨j.1 + 1, by have := i.2; omega⟩
      have hi1 : ¬ (i.1 + 1 < p) := by have := i.2; omega
      have hj1 : 0 < (⟨j.1 + 1, by have := i.2; omega⟩ : Fin q).1 := by dsimp; omega
      rw [dif_neg hi1, dif_pos hj1] at hstep
      have hjeq : (⟨(⟨j.1 + 1, by have := i.2; omega⟩ : Fin q).1 - 1, by omega⟩ : Fin q) = j :=
        Fin.ext rfl
      rw [hjeq] at hstep
      exact hstep.symm
    | succ d ih =>
      intro i j hd hlt
      have hi1 : i.1 + 1 < p := by have := i.2; omega
      have hj1 : j.1 + 1 < q := by have := i.2; omega
      have hstep := hM i ⟨j.1 + 1, hj1⟩
      rw [dif_pos hi1, dif_pos (by dsimp; omega)] at hstep
      have hjeq : (⟨(⟨j.1 + 1, hj1⟩ : Fin q).1 - 1, by omega⟩ : Fin q) = j :=
        Fin.ext rfl
      rw [hjeq] at hstep
      rw [← hstep]
      exact ih ⟨i.1 + 1, hi1⟩ ⟨j.1 + 1, hj1⟩ (by dsimp; omega) (by dsimp; omega)
  intro i j hlt
  exact haux (p - 1 - i.1) i j rfl hlt

private theorem toeplitzBuild_param (p q : ℕ) (M : Fin p → Fin q → ℚ)
    (hM : Intertwines p q M) :
    toeplitzBuild p q (toeplitzParam p q M) = M := by
  funext i j
  unfold toeplitzBuild toeplitzParam
  by_cases hband : i.1 + q ≤ j.1 + min p q
  · rw [dif_pos hband, intertwines_band p q M hM i j hband]
    exact congrArg (M ⟨0, by have := i.2; omega⟩) (Fin.ext (by dsimp; have := j.2; omega))
  · rw [dif_neg hband]
    by_cases hpq : p ≤ q
    · exact (intertwines_below_band p q M hM i j (by omega)).symm
    · exact (intertwines_below_diag p q M hM j i (by omega)).symm

private theorem list_sum_map_add {α : Type} (l : List α) (f g : α → ℕ) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_map_mul_left {α : Type} (l : List α) (c : ℕ) (f : α → ℕ) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [Nat.mul_add]

private theorem list_sum_map_mul_right {α : Type} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [Nat.add_mul]

private theorem list_sum_map_le {α : Type} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_refl 0
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem count_indicator_eq (lam : List ℕ) (s : ℕ) :
    (lam.map (fun a => if s < a then 1 else 0)).sum = conjPart lam s := by
  induction lam with
  | nil => rfl
  | cons a t ih =>
    unfold conjPart
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases h : s < a
    · simp only [h, decide_true, List.length_cons, ↓reduceIte]
      have : (t.filter (fun x => decide (s < x))).length = conjPart t s := rfl
      rw [this, ih]; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      have : (t.filter (fun x => decide (s < x))).length = conjPart t s := rfl
      rw [this, ih]; omega

private def indSum (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => indSum a b m + (if m < a then 1 else 0) * (if m < b then 1 else 0)

private theorem indSum_eq_min (a b : ℕ) :
    ∀ m, a ≤ m → b ≤ m → indSum a b m = min a b
  | 0, ha, hb => by unfold indSum; omega
  | m + 1, ha, hb => by
    unfold indSum
    by_cases h1 : m < a
    · by_cases h2 : m < b
      · have ha' : a = m + 1 := by omega
        have hb' : b = m + 1 := by omega
        subst ha'; subst hb'
        have hstep : indSum (m + 1) (m + 1) m = m := by
          have hgen : ∀ k, k ≤ m + 1 → indSum (m + 1) (m + 1) k = k := by
            intro k hk
            induction k with
            | zero => rfl
            | succ k ih =>
              unfold indSum
              rw [ih (by omega), if_pos (show k < m + 1 by omega)]
          exact hgen m (by omega)
        rw [hstep, if_pos (show m < m + 1 by omega)]; omega
      · have hgen : ∀ k, b ≤ k → indSum a b k = b := by
          intro k hk
          induction k with
          | zero =>
            have hb0 : b = 0 := by omega
            subst hb0; rfl
          | succ k ih =>
            unfold indSum
            by_cases hbk : b ≤ k
            · rw [ih hbk, if_neg (show ¬ k < b by omega)]; omega
            · have heq : b = k + 1 := by omega
              subst heq
              have hlt : ∀ t, t ≤ k → indSum a (k + 1) t = t := by
                intro t ht
                induction t with
                | zero => rfl
                | succ t iht =>
                  unfold indSum
                  rw [iht (by omega), if_pos (show t < a by omega), if_pos (show t < k + 1 by omega)]
              rw [hlt k (le_refl k), if_pos (show k < a by omega), if_pos (show k < k + 1 by omega)]
        rw [hgen m (by omega), if_pos h1, if_neg h2]; omega
    · by_cases h2 : m < b
      · have hgen : ∀ k, a ≤ k → indSum a b k = a := by
          intro k hk
          induction k with
          | zero =>
            have ha0 : a = 0 := by omega
            subst ha0; rfl
          | succ k ih =>
            unfold indSum
            by_cases hak : a ≤ k
            · rw [ih hak, if_neg (show ¬ k < a by omega)]; omega
            · have heq : a = k + 1 := by omega
              subst heq
              have hlt : ∀ t, t ≤ k → indSum (k + 1) b t = t := by
                intro t ht
                induction t with
                | zero => rfl
                | succ t iht =>
                  unfold indSum
                  rw [iht (by omega), if_pos (show t < k + 1 by omega), if_pos (show t < b by omega)]
              rw [hlt k (le_refl k), if_pos (show k < k + 1 by omega), if_pos (show k < b by omega)]
        rw [hgen m (by omega), if_neg h1, if_pos h2]; omega
      · rw [indSum_eq_min a b m (by omega) (by omega), if_neg h1, if_neg h2]; omega

private theorem centDim_indSum_eq (lam : List ℕ) :
    ∀ m, (lam.map (fun a => (lam.map (fun b => indSum a b m)).sum)).sum = conjSqSum lam m
  | 0 => by
    unfold conjSqSum indSum
    have h0 : ∀ l : List ℕ, (l.map (fun _ => 0)).sum = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons _ t ih => simp only [List.map_cons, List.sum_cons, ih]
    have h1 : (lam.map (fun _ => (lam.map (fun _ => 0)).sum)).sum = 0 := by
      rw [show (fun _ : ℕ => (lam.map (fun _ => 0)).sum) = fun _ => 0 from by
        funext _; exact h0 lam]
      exact h0 lam
    exact h1
  | m + 1 => by
    unfold conjSqSum
    have hstep :
        (lam.map (fun a => (lam.map (fun b => indSum a b (m + 1))).sum)).sum =
        (lam.map (fun a => (lam.map (fun b => indSum a b m)).sum)).sum +
        (lam.map (fun a => (lam.map (fun b => (if m < a then 1 else 0) * (if m < b then 1 else 0))).sum)).sum := by
      rw [← list_sum_map_add]
      congr 1
      apply List.map_congr_left
      intro a _
      rw [← list_sum_map_add]
      rfl
    rw [hstep, centDim_indSum_eq lam m]
    congr 1
    have hfact :
        (lam.map (fun a => (lam.map (fun b => (if m < a then 1 else 0) * (if m < b then 1 else 0))).sum)).sum =
        conjPart lam m * conjPart lam m := by
      have h1 : ∀ a, (lam.map (fun b => (if m < a then 1 else 0) * (if m < b then 1 else 0))).sum =
          (if m < a then 1 else 0) * conjPart lam m := by
        intro a
        rw [list_sum_map_mul_left, count_indicator_eq]
      have h2 : (lam.map (fun a => (lam.map (fun b => (if m < a then 1 else 0) * (if m < b then 1 else 0))).sum)) =
          lam.map (fun a => (if m < a then 1 else 0) * conjPart lam m) := by
        apply List.map_congr_left; intro a _; exact h1 a
      rw [h2, list_sum_map_mul_right, count_indicator_eq]
    exact hfact

private theorem part2_proof : Part2 := by
  refine ⟨fun p q v => ⟨intertwines_toeplitzBuild p q v, toeplitzParam_build p q v⟩,
          toeplitzBuild_param, ?_⟩
  intro lam M hM
  constructor
  · unfold centDimSum
    rw [← centDim_indSum_eq lam M]
    congr 1
    apply List.map_congr_left
    intro a ha
    congr 1
    apply List.map_congr_left
    intro b hb
    exact (indSum_eq_min a b M (hM a ha) (hM b hb)).symm
  · unfold centDimSum
    have hle : (lam.map (fun a => (lam.map (fun b => min a b)).sum)).sum ≤
        (lam.map (fun a => (lam.map (fun b => a * b)).sum)).sum := by
      apply list_sum_map_le
      intro a _
      apply list_sum_map_le
      intro b _
      cases a with
      | zero => simp
      | succ a =>
        cases b with
        | zero => simp
        | succ b =>
          have h1 : min (a + 1) (b + 1) ≤ a + 1 := Nat.min_le_left _ _
          have h2 : a + 1 ≤ (a + 1) * (b + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos b)
          omega
    have hprod : (lam.map (fun a => (lam.map (fun b => a * b)).sum)).sum = lam.sum * lam.sum := by
      have h1 : lam.map (fun a => (lam.map (fun b => a * b)).sum) =
          lam.map (fun a => a * lam.sum) := by
        apply List.map_congr_left
        intro a _
        rw [list_sum_map_mul_left, List.map_id']
      rw [h1, list_sum_map_mul_right, List.map_id']
    rw [← hprod]
    exact hle

/-! ### Section 3: `Part3` (Obstruction to Zariski-Local Sections on `U_{(1),(1)}`) -/

private theorem poly_top_deg (P : QPoly) (hP : PolyNonzero P) :
    ∃ d, P.coeff d ≠ 0 ∧ ∀ k, d < k → P.coeff k = 0 := by
  rcases hP with ⟨k0, hk0⟩
  have haux : ∀ m, (∃ k, k ≤ m ∧ P.coeff k ≠ 0) →
      ∃ d, d ≤ m ∧ P.coeff d ≠ 0 ∧ ∀ k, d < k → k ≤ m → P.coeff k = 0 := by
    intro m
    induction m with
    | zero =>
      rintro ⟨k, hk, hne⟩
      have hk0' : k = 0 := by omega
      subst hk0'
      exact ⟨0, le_refl 0, hne, fun _ h1 h2 => by omega⟩
    | succ m ih =>
      rintro ⟨k, hk, hne⟩
      by_cases hm : P.coeff (m + 1) = 0
      · have hk' : k ≤ m := by
          by_cases heq : k = m + 1
          · subst heq; exact absurd hm hne
          · omega
        rcases ih ⟨k, hk', hne⟩ with ⟨d, hd, hdne, hdmax⟩
        refine ⟨d, by omega, hdne, fun r hr1 hr2 => ?_⟩
        by_cases hrm : r = m + 1
        · subst hrm; exact hm
        · exact hdmax r hr1 (by omega)
      · exact ⟨m + 1, le_refl _, hm, fun _ h1 h2 => by omega⟩
  have hk0b : k0 ≤ P.bound := by
    by_cases h : P.bound < k0
    · exact absurd (P.above k0 h) hk0
    · omega
  rcases haux P.bound ⟨k0, hk0b, hk0⟩ with ⟨d, _, hdne, hdmax⟩
  refine ⟨d, hdne, fun k hk => ?_⟩
  by_cases hkb : k ≤ P.bound
  · exact hdmax k hk hkb
  · exact P.above k (by omega)

private theorem polyMul_top_deg (P Q : QPoly) (dp dq : ℕ)
    (hp : P.coeff dp ≠ 0) (hp_top : ∀ k, dp < k → P.coeff k = 0)
    (hq : Q.coeff dq ≠ 0) (hq_top : ∀ k, dq < k → Q.coeff k = 0) :
    (polyMul P Q).coeff (dp + dq) ≠ 0 ∧ ∀ k, dp + dq < k → (polyMul P Q).coeff k = 0 := by
  constructor
  · dsimp only [polyMul]
    have hconv : ∀ i, i ≤ dp + dq →
        convSum P.coeff Q.coeff i (dp + dq) = if dp ≤ i then P.coeff dp * Q.coeff dq else 0 := by
      intro i hi
      induction i with
      | zero =>
        unfold convSum
        by_cases h0 : dp = 0
        · subst h0; simp
        · rw [if_neg (by omega), hq_top (dp + dq) (by omega)]; ring
      | succ i ih =>
        unfold convSum
        rw [ih (by omega)]
        by_cases h1 : dp ≤ i
        · rw [if_pos h1, if_pos (by omega), hp_top (i + 1) (by omega)]; ring
        · by_cases h2 : dp = i + 1
          · subst h2; rw [if_neg (by omega), if_pos (le_refl _), Nat.add_sub_cancel_left]; ring
          · rw [if_neg h1, if_neg (by omega), hq_top (dp + dq - (i + 1)) (by omega)]; ring
    rw [hconv (dp + dq) (le_refl _), if_pos (by omega)]
    intro hm
    exact hp (rat_eq_zero_of_mul_eq_zero hq (by rw [mul_comm]; exact hm))
  · intro k hk
    dsimp only [polyMul]
    have hconv : ∀ i, i ≤ k → convSum P.coeff Q.coeff i k = 0 := by
      intro i hi
      induction i with
      | zero =>
        unfold convSum
        rw [hq_top k (by omega)]; ring
      | succ i ih =>
        unfold convSum
        rw [ih (by omega)]
        by_cases h1 : dp < i + 1
        · rw [hp_top (i + 1) h1]; ring
        · rw [hq_top (k - (i + 1)) (by omega)]; ring
    exact hconv k (le_refl k)

private theorem polyMul_nonzero {P Q : QPoly} (hP : PolyNonzero P) (hQ : PolyNonzero Q) :
    PolyNonzero (polyMul P Q) := by
  rcases poly_top_deg P hP with ⟨dp, hdp, hdp_top⟩
  rcases poly_top_deg Q hQ with ⟨dq, hdq, hdq_top⟩
  exact ⟨dp + dq, (polyMul_top_deg P Q dp dq hdp hdp_top hdq hdq_top).1⟩

private theorem convSum_comm (P Q : ℕ → ℚ) :
    ∀ k, convSum P Q k k = convSum Q P k k := by
  intro k
  have haux : ∀ m, m ≤ k →
      convSum P Q m k =
        finSum (m + 1) (fun i => P i.1 * Q (k - i.1)) := by
    intro m hm
    induction m with
    | zero => unfold convSum; change P 0 * Q k = 0 + P 0 * Q (k - 0); rw [Nat.sub_zero]; ring
    | succ m ih =>
      unfold convSum finSum
      rw [ih (by omega)]
  have haux2 : ∀ m, m ≤ k → convSum Q P m k = finSum (m + 1) (fun i => Q i.1 * P (k - i.1)) := by
    intro m hm; induction m with
    | zero => unfold convSum; change Q 0 * P k = 0 + Q 0 * P (k - 0); rw [Nat.sub_zero]; ring
    | succ m ih => unfold convSum finSum; rw [ih (by omega)]
  rw [haux k (le_refl k), haux2 k (le_refl k)]
  have hrev : ∀ (n : ℕ) (f : Fin n → ℚ),
      finSum n f = finSum n (fun i => f ⟨n - 1 - i.1, by have := i.2; omega⟩) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro f
      have hpull : ∀ (m : ℕ) (g : Fin (m + 1) → ℚ),
          finSum (m + 1) g = g ⟨0, Nat.succ_pos m⟩ +
            finSum m (fun i => g ⟨i.1 + 1, by have := i.2; omega⟩) := by
        intro m
        induction m with
        | zero =>
          intro g
          change 0 + g ⟨0, Nat.succ_pos 0⟩ = g ⟨0, Nat.succ_pos 0⟩ + 0
          ring
        | succ m ihm =>
          intro g
          change finSum (m + 1) (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + g ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ =
                 g ⟨0, Nat.succ_pos (m + 1)⟩ +
                 (finSum m (fun i => g ⟨i.1 + 1, by have := i.2; omega⟩) + g ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
          rw [ihm (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
          ring
      rw [hpull n (fun i => f ⟨n + 1 - 1 - i.1, by have := i.2; omega⟩)]
      change finSum n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨n, Nat.lt_succ_self n⟩ = _
      rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
      have h1 : (⟨n + 1 - 1 - 0, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ :=
        Fin.ext rfl
      rw [h1]
      have h2 : finSum n (fun i => f ⟨n - 1 - i.1, by have := i.2; omega⟩) =
          finSum n (fun i => f ⟨n + 1 - 1 - (i.1 + 1), by have := i.2; omega⟩) := by
        apply finSum_ext; intro i
        exact congrArg f (Fin.ext (by dsimp; omega))
      rw [h2]; ring
  rw [hrev (k + 1) (fun i => P i.1 * Q (k - i.1))]
  apply finSum_ext; intro i
  dsimp only
  have h1 : k + 1 - 1 - i.1 = k - i.1 := by omega
  have h2 : k - (k - i.1) = i.1 := by have := i.2; omega
  rw [h1, h2]; ring

private theorem polyMul_comm (P Q : QPoly) : PolyEq (polyMul P Q) (polyMul Q P) := by
  intro k; exact convSum_comm P.coeff Q.coeff k

private theorem polyMul_congr {P1 P2 Q1 Q2 : QPoly}
    (hP : PolyEq P1 P2) (hQ : PolyEq Q1 Q2) :
    PolyEq (polyMul P1 Q1) (polyMul P2 Q2) := by
  intro k
  dsimp only [polyMul]
  have haux : ∀ i, convSum P1.coeff Q1.coeff i k = convSum P2.coeff Q2.coeff i k := by
    intro i
    induction i with
    | zero => unfold convSum; rw [hP 0, hQ k]
    | succ i ih => unfold convSum; rw [ih, hP (i + 1), hQ (k - (i + 1))]
  exact haux k

private theorem convSum_eq_finSum (P Q : ℕ → ℚ) (k : ℕ) :
    convSum P Q k k = finSum (k + 1) (fun i => P i.1 * Q (k - i.1)) := by
  have haux : ∀ m, m ≤ k → convSum P Q m k = finSum (m + 1) (fun i => P i.1 * Q (k - i.1)) := by
    intro m hm
    induction m with
    | zero => unfold convSum; change P 0 * Q k = 0 + P 0 * Q (k - 0); rw [Nat.sub_zero]; ring
    | succ m ih => unfold convSum finSum; rw [ih (by omega)]
  exact haux k (le_refl k)

private theorem polyMul_assoc (P Q R : QPoly) :
    PolyEq (polyMul (polyMul P Q) R) (polyMul P (polyMul Q R)) := by
  intro k
  dsimp only [polyMul]
  rw [convSum_eq_finSum, convSum_eq_finSum]
  have hL : finSum (k + 1) (fun s => convSum P.coeff Q.coeff s.1 s.1 * R.coeff (k - s.1)) =
      finSum (k + 1) (fun i => finSum (k + 1) (fun j =>
        if i.1 + j.1 ≤ k then P.coeff i.1 * Q.coeff j.1 * R.coeff (k - i.1 - j.1) else 0)) := by
    have h1 : ∀ s : Fin (k + 1),
        convSum P.coeff Q.coeff s.1 s.1 * R.coeff (k - s.1) =
        finSum (k + 1) (fun i => if i.1 ≤ s.1 then
          P.coeff i.1 * Q.coeff (s.1 - i.1) * R.coeff (k - s.1) else 0) := by
      intro s
      rw [convSum_eq_finSum, ← finSum_mul_right]
      have hpad : ∀ m (hm : s.1 ≤ m),
          finSum (s.1 + 1) (fun i => P.coeff i.1 * Q.coeff (s.1 - i.1) * R.coeff (k - s.1)) =
          finSum (m + 1) (fun i => if i.1 ≤ s.1 then
            P.coeff i.1 * Q.coeff (s.1 - i.1) * R.coeff (k - s.1) else 0) := by
        intro m
        induction m with
        | zero =>
          intro hm
          have hs0 : s.1 = 0 := by omega
          rw [hs0]
          apply finSum_ext; intro i
          rw [if_pos (by have := i.2; omega)]
        | succ m ih =>
          intro hm
          by_cases hsm : s.1 ≤ m
          · change finSum (s.1 + 1) (fun i => P.coeff i.1 * Q.coeff (s.1 - i.1) * R.coeff (k - s.1)) =
                   finSum (m + 1) (fun i => if i.1 ≤ s.1 then P.coeff i.1 * Q.coeff (s.1 - i.1) * R.coeff (k - s.1) else 0) +
                   (if m + 1 ≤ s.1 then P.coeff (m + 1) * Q.coeff (s.1 - (m + 1)) * R.coeff (k - s.1) else 0)
            rw [← ih hsm, if_neg (by omega)]; ring
          · have heq : s.1 = m + 1 := by omega
            rw [heq]
            apply finSum_ext; intro i
            rw [if_pos (by have := i.2; omega)]
      exact hpad k (by have := s.2; omega)
    rw [finSum_ext h1, finSum_swap]
    apply finSum_ext; intro i
    have hshift : ∀ m (hm : m ≤ k),
        finSum (m + 1) (fun s => if i.1 ≤ s.1 then
          P.coeff i.1 * Q.coeff (s.1 - i.1) * R.coeff (k - s.1) else 0) =
        finSum (m + 1) (fun j => if i.1 + j.1 ≤ m then
          P.coeff i.1 * Q.coeff j.1 * R.coeff (k - i.1 - j.1) else 0) := by
      intro m
      induction m with
      | zero =>
        intro _
        apply finSum_ext; intro s
        have hs0 : s.1 = 0 := by have := s.2; omega
        rw [hs0]
        by_cases hi0 : i.1 = 0
        · rw [hi0]; simp
        · rw [if_neg (by omega), if_neg (by omega)]
      | succ m ih =>
        intro hm
        unfold finSum
        dsimp only
        rw [ih (by omega)]
        by_cases him : i.1 ≤ m + 1
        · rw [if_pos him]
          have hdiff :
              finSum (m + 1) (fun j : Fin (m + 1) =>
                if i.1 + j.1 ≤ m + 1 then P.coeff i.1 * Q.coeff j.1 * R.coeff (k - i.1 - j.1) else 0) +
              (if i.1 + (m + 1) ≤ m + 1 then P.coeff i.1 * Q.coeff (m + 1) * R.coeff (k - i.1 - (m + 1)) else 0) =
              finSum (m + 1) (fun j : Fin (m + 1) =>
                if i.1 + j.1 ≤ m then P.coeff i.1 * Q.coeff j.1 * R.coeff (k - i.1 - j.1) else 0) +
              P.coeff i.1 * Q.coeff (m + 1 - i.1) * R.coeff (k - (m + 1)) := by
            by_cases hi0 : i.1 = 0
            · rw [hi0]
              simp only [Nat.zero_add, Nat.sub_zero, le_refl, ↓reduceIte]
              have heq : finSum (m + 1) (fun j : Fin (m + 1) =>
                  if j.1 ≤ m + 1 then P.coeff 0 * Q.coeff j.1 * R.coeff (k - j.1) else 0) =
                  finSum (m + 1) (fun j : Fin (m + 1) =>
                  if j.1 ≤ m then P.coeff 0 * Q.coeff j.1 * R.coeff (k - j.1) else 0) := by
                apply finSum_ext; intro j
                have hj : j.1 ≤ m := by have := j.2; omega
                rw [if_pos (by omega), if_pos hj]
              rw [heq]
            · rw [if_neg (by omega)]
              have hsplit : finSum (m + 1) (fun j : Fin (m + 1) =>
                  if i.1 + j.1 ≤ m + 1 then P.coeff i.1 * Q.coeff j.1 * R.coeff (k - i.1 - j.1) else 0) =
                finSum (m + 1) (fun j : Fin (m + 1) =>
                  (if i.1 + j.1 ≤ m then P.coeff i.1 * Q.coeff j.1 * R.coeff (k - i.1 - j.1) else 0) +
                  (if j = ⟨m + 1 - i.1, by omega⟩ then
                    P.coeff i.1 * Q.coeff j.1 * R.coeff (k - i.1 - j.1) else 0)) := by
                apply finSum_ext; intro j
                by_cases hjm : i.1 + j.1 ≤ m
                · have hne : j ≠ ⟨m + 1 - i.1, by omega⟩ := fun h => by
                    have := congrArg Fin.val h; dsimp at this; omega
                  rw [if_pos (by omega), if_pos hjm, if_neg hne]; ring
                · by_cases hjeq : i.1 + j.1 = m + 1
                  · have heq' : j = ⟨m + 1 - i.1, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [if_pos (by omega), if_neg hjm, if_pos heq']; ring
                  · have hne : j ≠ ⟨m + 1 - i.1, by omega⟩ := fun h => by
                      have := congrArg Fin.val h; dsimp at this; omega
                    rw [if_neg (by omega), if_neg hjm, if_neg hne]; ring
              rw [hsplit, finSum_add, finSum_ite_eq]
              dsimp only
              have hsub : k - i.1 - (m + 1 - i.1) = k - (m + 1) := by omega
              rw [hsub]; ring
          exact hdiff.symm
        · rw [if_neg him, if_neg (by omega)]
          have heq : finSum (m + 1) (fun j : Fin (m + 1) =>
              if i.1 + j.1 ≤ m then P.coeff i.1 * Q.coeff j.1 * R.coeff (k - i.1 - j.1) else 0) =
              finSum (m + 1) (fun j : Fin (m + 1) =>
              if i.1 + j.1 ≤ m + 1 then P.coeff i.1 * Q.coeff j.1 * R.coeff (k - i.1 - j.1) else 0) := by
            apply finSum_ext; intro j
            rw [if_neg (by omega), if_neg (by omega)]
          rw [heq]
    exact hshift k (le_refl k)
  have hR : finSum (k + 1) (fun i => P.coeff i.1 * convSum Q.coeff R.coeff (k - i.1) (k - i.1)) =
      finSum (k + 1) (fun i => finSum (k + 1) (fun j =>
        if i.1 + j.1 ≤ k then P.coeff i.1 * Q.coeff j.1 * R.coeff (k - i.1 - j.1) else 0)) := by
    apply finSum_ext; intro i
    rw [convSum_eq_finSum, ← finSum_mul_left]
    have hpad : ∀ m (hm : k - i.1 ≤ m),
        finSum (k - i.1 + 1) (fun j => P.coeff i.1 * (Q.coeff j.1 * R.coeff (k - i.1 - j.1))) =
        finSum (m + 1) (fun j => if i.1 + j.1 ≤ k then
          P.coeff i.1 * Q.coeff j.1 * R.coeff (k - i.1 - j.1) else 0) := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hki : k - i.1 = 0 := by omega
        have hi_eq : i.1 = k := by have := i.2; omega
        rw [hki]
        apply finSum_ext; intro j
        have hj0 : j.1 = 0 := by have := j.2; omega
        rw [hj0, hi_eq, if_pos (by omega)]; ring
      | succ m ih =>
        intro hm
        by_cases hkm : k - i.1 ≤ m
        · change finSum (k - i.1 + 1) (fun j => P.coeff i.1 * (Q.coeff j.1 * R.coeff (k - i.1 - j.1))) =
                 finSum (m + 1) (fun j => if i.1 + j.1 ≤ k then P.coeff i.1 * Q.coeff j.1 * R.coeff (k - i.1 - j.1) else 0) +
                 (if i.1 + (m + 1) ≤ k then P.coeff i.1 * Q.coeff (m + 1) * R.coeff (k - i.1 - (m + 1)) else 0)
          rw [← ih hkm, if_neg (by omega)]; ring
        · have heq : k - i.1 = m + 1 := by omega
          rw [heq]
          apply finSum_ext; intro j
          rw [if_pos (by have := j.2; omega)]; ring
    exact hpad k (by omega)
  rw [hL, hR]

private theorem polyMul_one (P : QPoly) : PolyEq (polyMul P polyOne) P := by
  intro k
  dsimp only [polyMul]
  rw [convSum_eq_finSum]
  have h : finSum (k + 1) (fun i => P.coeff i.1 * polyOne.coeff (k - i.1)) =
      finSum (k + 1) (fun i => if i = ⟨k, Nat.lt_succ_self k⟩ then P.coeff i.1 else 0) := by
    apply finSum_ext; intro i
    unfold polyOne
    dsimp only
    by_cases hik : i = ⟨k, Nat.lt_succ_self k⟩
    · subst hik; simp
    · have hne : k - i.1 ≠ 0 := by
        have := i.2; intro h0; apply hik; exact Fin.ext (by dsimp; omega)
      rw [if_neg hne, if_neg hik]; ring
  rw [h, finSum_ite_eq ⟨k, Nat.lt_succ_self k⟩ (fun i => P.coeff i.1)]

private theorem polyMul_cancel_left {A B C : QPoly} (hA : PolyNonzero A)
    (h : PolyEq (polyMul A B) (polyMul A C)) : PolyEq B C := by
  let D : QPoly := {
    coeff := fun k => B.coeff k - C.coeff k
    bound := max B.bound C.bound
    above := fun k hk => by rw [B.above k (by omega), C.above k (by omega)]; ring
  }
  have hAD : ∀ k, (polyMul A D).coeff k = 0 := by
    intro k
    dsimp only [polyMul]
    have haux : ∀ i, convSum A.coeff D.coeff i k =
        convSum A.coeff B.coeff i k - convSum A.coeff C.coeff i k := by
      intro i
      induction i with
      | zero => unfold convSum; dsimp only [D]; ring
      | succ i ih => unfold convSum; rw [ih]; dsimp only [D]; ring
    rw [haux k]
    have hk := h k
    dsimp only [polyMul] at hk
    rw [hk]; ring
  intro k
  by_cases hDk : D.coeff k = 0
  · dsimp only [D] at hDk
    calc B.coeff k = C.coeff k + (B.coeff k - C.coeff k) := by ring
      _ = C.coeff k := by rw [hDk]; ring
  · exfalso
    rcases polyMul_nonzero hA ⟨k, hDk⟩ with ⟨m, hm⟩
    exact hm (hAD m)

private theorem no_poly_sq_eq_t_sq (P Q : QPoly) (hQ : PolyNonzero Q) :
    ¬ PolyEq (polyMul P P) (polyMul polyT (polyMul Q Q)) := by
  intro heq
  have hT : PolyNonzero polyT := ⟨1, by unfold polyT; simp⟩
  have hQQ : PolyNonzero (polyMul Q Q) := polyMul_nonzero hQ hQ
  have hTQQ : PolyNonzero (polyMul polyT (polyMul Q Q)) := polyMul_nonzero hT hQQ
  have hPP : PolyNonzero (polyMul P P) := by
    rcases hTQQ with ⟨k, hk⟩
    exact ⟨k, by rw [heq k]; exact hk⟩
  have hP : PolyNonzero P := by
    rcases hPP with ⟨k, hk⟩
    by_cases h0 : ∀ i, P.coeff i = 0
    · exfalso
      apply hk
      dsimp only [polyMul]
      rw [convSum_eq_finSum]
      exact finSum_eq_zero_of_all (fun i => by rw [h0 i.1]; ring)
    · -- Constructively find nonzero coeff of P in [0, P.bound]
      have hfind : ∀ m, (∃ i, i ≤ m ∧ P.coeff i ≠ 0) ∨ (∀ i, i ≤ m → P.coeff i = 0) := by
        intro m
        induction m with
        | zero =>
          by_cases hz : P.coeff 0 = 0
          · exact Or.inr (fun i hi => by
            have hi0 : i = 0 := by omega
            subst hi0; exact hz)
          · exact Or.inl ⟨0, le_refl 0, hz⟩
        | succ m ih =>
          rcases ih with ⟨i, hi, hne⟩ | hall
          · exact Or.inl ⟨i, by omega, hne⟩
          · by_cases hz : P.coeff (m + 1) = 0
            · right; intro i hi
              by_cases him : i ≤ m
              · exact hall i him
              · have him1 : i = m + 1 := by omega
                subst him1; exact hz
            · exact Or.inl ⟨m + 1, le_refl _, hz⟩
      rcases hfind P.bound with ⟨i, _, hne⟩ | hall
      · exact ⟨i, hne⟩
      · exfalso; apply h0; intro i
        by_cases hi : i ≤ P.bound
        · exact hall i hi
        · exact P.above i (by omega)
  rcases poly_top_deg P hP with ⟨dp, hdp, hdp_top⟩
  rcases poly_top_deg Q hQ with ⟨dq, hdq, hdq_top⟩
  have h1 := polyMul_top_deg P P dp dp hdp hdp_top hdp hdp_top
  have h2 := polyMul_top_deg Q Q dq dq hdq hdq_top hdq hdq_top
  have hT_top : polyT.coeff 1 ≠ 0 ∧ ∀ k, 1 < k → polyT.coeff k = 0 :=
    ⟨by unfold polyT; simp, fun k hk => by unfold polyT; dsimp only; rw [if_neg (by omega)]⟩
  have h3 := polyMul_top_deg polyT (polyMul Q Q) 1 (dq + dq) hT_top.1 hT_top.2 h2.1 h2.2
  have hle1 : dp + dp ≤ 1 + (dq + dq) := by
    by_cases hgt : 1 + (dq + dq) < dp + dp
    · exact absurd (by rw [heq]; exact h3.2 (dp + dp) hgt) h1.1
    · omega
  have hle2 : 1 + (dq + dq) ≤ dp + dp := by
    by_cases hgt : dp + dp < 1 + (dq + dq)
    · exact absurd (by rw [← heq]; exact h1.2 (1 + (dq + dq)) hgt) h3.1
    · omega
  omega

private theorem polyEq_trans {A B C : QPoly} (h1 : PolyEq A B) (h2 : PolyEq B C) :
    PolyEq A C := fun k => (h1 k).trans (h2 k)

private theorem polyEq_symm {A B : QPoly} (h : PolyEq A B) : PolyEq B A :=
  fun k => (h k).symm

private theorem rf_sq_eq_t_impossible' {g1 g2 x : RatFun}
    (hg1 : IsRatFun g1) (hx : IsRatFun x)
    (hg2_nz : PolyNonzero g2.1)
    (heq1 : rfEq (rfMul rfT g2) (rfMul g1 x))
    (heq2 : rfEq g1 (rfMul g2 x)) : False := by
  -- From heq1: (polyT * g2.1) * (g1.2 * x.2) = (g1.1 * x.1) * (polyOne * g2.2)
  -- From heq2: g1.1 * (g2.2 * x.2) = (g2.1 * x.1) * g1.2
  -- Multiply heq1 by x.2:
  -- LHS = (polyT * g2.1) * (g1.2 * x.2) * x.2 = (g2.1 * g1.2) * (polyT * (x.2 * x.2))
  -- RHS = (g1.1 * x.1) * (polyOne * g2.2) * x.2
  --     = (g1.1 * (g2.2 * x.2)) * x.1 = ((g2.1 * x.1) * g1.2) * x.1 = (g2.1 * g1.2) * (x.1 * x.1)
  have hF_nz : PolyNonzero (polyMul g2.1 g1.2) := polyMul_nonzero hg2_nz hg1
  have hL : PolyEq
      (polyMul (polyMul (polyMul polyT g2.1) (polyMul g1.2 x.2)) x.2)
      (polyMul (polyMul g2.1 g1.2) (polyMul polyT (polyMul x.2 x.2))) := by
    refine polyEq_trans (polyMul_assoc (polyMul polyT g2.1) (polyMul g1.2 x.2) x.2) ?_
    refine polyEq_trans (polyMul_congr (polyMul_comm polyT g2.1) (polyMul_assoc g1.2 x.2 x.2)) ?_
    refine polyEq_trans (polyMul_assoc g2.1 polyT (polyMul g1.2 (polyMul x.2 x.2))) ?_
    refine polyEq_trans (polyMul_congr (fun _ => rfl)
      (polyEq_trans (polyEq_symm (polyMul_assoc polyT g1.2 (polyMul x.2 x.2)))
        (polyEq_trans (polyMul_congr (polyMul_comm polyT g1.2) (fun _ => rfl))
          (polyMul_assoc g1.2 polyT (polyMul x.2 x.2))))) ?_
    exact polyEq_symm (polyMul_assoc g2.1 g1.2 (polyMul polyT (polyMul x.2 x.2)))
  have hR : PolyEq
      (polyMul (polyMul (polyMul g1.1 x.1) (polyMul polyOne g2.2)) x.2)
      (polyMul (polyMul g2.1 g1.2) (polyMul x.1 x.1)) := by
    have hone : PolyEq (polyMul polyOne g2.2) g2.2 :=
      polyEq_trans (polyMul_comm polyOne g2.2) (polyMul_one g2.2)
    refine polyEq_trans (polyMul_congr (polyMul_congr (fun _ => rfl) hone) (fun _ => rfl)) ?_
    refine polyEq_trans (polyMul_assoc (polyMul g1.1 x.1) g2.2 x.2) ?_
    refine polyEq_trans (polyMul_assoc g1.1 x.1 (polyMul g2.2 x.2)) ?_
    refine polyEq_trans (polyMul_congr (fun _ => rfl) (polyMul_comm x.1 (polyMul g2.2 x.2))) ?_
    refine polyEq_trans (polyEq_symm (polyMul_assoc g1.1 (polyMul g2.2 x.2) x.1)) ?_
    refine polyEq_trans (polyMul_congr heq2 (fun _ => rfl)) ?_
    refine polyEq_trans (polyMul_congr (polyMul_assoc g2.1 x.1 g1.2) (fun _ => rfl)) ?_
    refine polyEq_trans (polyMul_congr (polyMul_congr (fun _ => rfl) (polyMul_comm x.1 g1.2)) (fun _ => rfl)) ?_
    refine polyEq_trans (polyMul_congr (polyEq_symm (polyMul_assoc g2.1 g1.2 x.1)) (fun _ => rfl)) ?_
    exact polyMul_assoc (polyMul g2.1 g1.2) x.1 x.1
  have hmid : PolyEq
      (polyMul (polyMul (polyMul polyT g2.1) (polyMul g1.2 x.2)) x.2)
      (polyMul (polyMul (polyMul g1.1 x.1) (polyMul polyOne g2.2)) x.2) :=
    polyMul_congr heq1 (fun _ => rfl)
  have hsq : PolyEq (polyMul x.1 x.1) (polyMul polyT (polyMul x.2 x.2)) :=
    polyMul_cancel_left hF_nz (polyEq_symm (polyEq_trans (polyEq_symm hL) (polyEq_trans hmid hR)))
  exact no_poly_sq_eq_t_sq x.1 x.2 hx hsq

private theorem poly_zero_or_nonzero (P : QPoly) :
    PolyNonzero P ∨ (∀ k, P.coeff k = 0) := by
  have hfind : ∀ m, (∃ i, i ≤ m ∧ P.coeff i ≠ 0) ∨ (∀ i, i ≤ m → P.coeff i = 0) := by
    intro m
    induction m with
    | zero =>
      by_cases hz : P.coeff 0 = 0
      · exact Or.inr (fun i hi => by
            have hi0 : i = 0 := by omega
            subst hi0; exact hz)
      · exact Or.inl ⟨0, le_refl 0, hz⟩
    | succ m ih =>
      rcases ih with ⟨i, hi, hne⟩ | hall
      · exact Or.inl ⟨i, by omega, hne⟩
      · by_cases hz : P.coeff (m + 1) = 0
        · right; intro i hi
          by_cases him : i ≤ m
          · exact hall i him
          · have him1 : i = m + 1 := by omega
            subst him1; exact hz
        · exact Or.inl ⟨m + 1, le_refl _, hz⟩
  rcases hfind P.bound with ⟨i, _, hne⟩ | hall
  · exact Or.inl ⟨i, hne⟩
  · right; intro k
    by_cases hk : k ≤ P.bound
    · exact hall k hk
    · exact P.above k (by omega)

private theorem polyMul_eq_zero_left {A B : QPoly} (hA : ∀ k, A.coeff k = 0) :
    ∀ k, (polyMul A B).coeff k = 0 := by
  intro k
  dsimp only [polyMul]
  rw [convSum_eq_finSum]
  exact finSum_eq_zero_of_all (fun i => by rw [hA i.1]; ring)

private theorem part3_proof : Part3 := by
  rintro ⟨g11, g12, g21, g22, x1, x2, hg11, hg12, hg21, hg22, hx1, hx2, hdet, h1, h2, h3, h4⟩
  rcases poly_zero_or_nonzero g21.1 with hg21_nz | hg21_z
  · exact rf_sq_eq_t_impossible' hg11 hx1 hg21_nz h1 h3
  · -- g21.1 = 0 implies g11.1 = 0 via h3 : g11.1 * (g21.2 * x1.2) = (g21.1 * x1.1) * g11.2 = 0
    have hzero_rhs : ∀ k, (polyMul (polyMul g21.1 x1.1) g11.2).coeff k = 0 :=
      polyMul_eq_zero_left (polyMul_eq_zero_left hg21_z)
    have hg11_z : ∀ k, g11.1.coeff k = 0 := by
      rcases poly_zero_or_nonzero g11.1 with hg11_nz | hg11_z
      · exfalso
        rcases polyMul_nonzero hg11_nz (polyMul_nonzero hg21 hx1) with ⟨k, hk⟩
        exact hk ((h3 k).trans (hzero_rhs k))
      · exact hg11_z
    apply hdet
    intro k
    have hL : (polyMul (polyMul g11.1 g22.1) (polyMul g12.2 g21.2)).coeff k = 0 :=
      polyMul_eq_zero_left (polyMul_eq_zero_left hg11_z) k
    have hR : (polyMul (polyMul g12.1 g21.1) (polyMul g11.2 g22.2)).coeff k = 0 := by
      have h12_21 : ∀ m, (polyMul g12.1 g21.1).coeff m = 0 := fun m =>
        (polyMul_comm g12.1 g21.1 m).trans (polyMul_eq_zero_left hg21_z m)
      exact polyMul_eq_zero_left h12_21 k
    exact hL.trans hR.symm

/-! ### Section 4: `Part4` (Explicit 2-Chart Zariski-Local Sections on `Ũ_{(1),(1)}`) -/

private theorem rat_mul_ne_zero {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hm
  exact hb (rat_eq_zero_of_mul_eq_zero ha hm)

private theorem part4_proof : Part4 := by
  intro A x1 x2 hne htr hdet
  rcases A with ⟨a11, a12, a21, a22⟩
  unfold mat2Det at hdet
  dsimp only at htr hdet
  have ha22 : a22 = x1 + x2 - a11 := by
    calc a22 = a11 + a22 - a11 := by ring
      _ = x1 + x2 - a11 := by rw [htr]
  have ha12a21 : a12 * a21 = a11 * a22 - x1 * x2 := by
    calc a12 * a21 = a11 * a22 - (a11 * a22 - a12 * a21) := by ring
      _ = a11 * a22 - x1 * x2 := by rw [hdet]
  refine ⟨?_, ?_, ?_⟩
  · intro ha11
    constructor
    · unfold mat2Det sec1
      dsimp only
      have hfact : (a11 - x2) * (a22 - x1) - a12 * a21 = (x2 - x1) * (a11 - x2) := by
        rw [ha12a21, ha22]; ring
      rw [hfact]
      apply rat_mul_ne_zero
      · intro h0; apply hne
        calc x1 = x2 - (x2 - x1) := by ring
          _ = x2 := by rw [h0]; ring
      · intro h0; apply ha11
        calc a11 = x2 + (a11 - x2) := by ring
          _ = x2 := by rw [h0]; ring
    · unfold mat2Mul sec1 mat2Diag
      dsimp only
      congr 1
      · rw [ha12a21, ha22]; ring
      · rw [ha22]; ring
      · rw [ha22]; ring
      · rw [show a21 * a12 = a12 * a21 by ring, ha12a21, ha22]; ring
  · intro ha11
    constructor
    · unfold mat2Det sec2
      dsimp only
      have hfact : a12 * a21 - (a11 - x1) * (a22 - x2) = (x2 - x1) * (a11 - x1) := by
        rw [ha12a21, ha22]; ring
      rw [hfact]
      apply rat_mul_ne_zero
      · intro h0; apply hne
        calc x1 = x2 - (x2 - x1) := by ring
          _ = x2 := by rw [h0]; ring
      · intro h0; apply ha11
        calc a11 = x1 + (a11 - x1) := by ring
          _ = x1 := by rw [h0]; ring
    · unfold mat2Mul sec2 mat2Diag
      dsimp only
      congr 1
      · rw [ha22]; ring
      · rw [ha12a21, ha22]; ring
      · rw [show a21 * a12 = a12 * a21 by ring, ha12a21, ha22]; ring
      · rw [ha22]; ring
  · by_cases h : a11 = x2
    · exact Or.inr (fun h' => hne (h'.symm.trans h))
    · exact Or.inl h

end OMA.P_mo_390987

theorem OMA.solution : type_of% @OMA.S_mo_390987.main :=
  ⟨OMA.P_mo_390987.part1_proof,
   OMA.P_mo_390987.part2_proof,
   OMA.P_mo_390987.part3_proof,
   OMA.P_mo_390987.part4_proof⟩
