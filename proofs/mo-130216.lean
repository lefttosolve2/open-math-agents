import OMAStatements.S_mo_130216

/-!
Idea: Dan Sălăjan, https://mathoverflow.net/a/130927 (standard action of F on dyadic rationals,
cf. Savchuk arXiv:0803.0043, Prop. 1).
-/

namespace OMA.S_mo_130216.Pf

open Equiv

def fA (t : ℚ) : ℚ :=
  if t ≤ 0 then t else if t ≤ 1/2 then t/2 else if t ≤ 3/4 then t - 1/4 else if t ≤ 1 then 2*t-1 else t
def fAi (t : ℚ) : ℚ :=
  if t ≤ 0 then t else if t ≤ 1/4 then 2*t else if t ≤ 1/2 then t+1/4 else if t ≤ 1 then (t+1)/2 else t
def fB (t : ℚ) : ℚ :=
  if t ≤ 1/2 then t else if t ≤ 3/4 then t/2+1/4 else if t ≤ 7/8 then t - 1/8 else if t ≤ 1 then 2*t-1 else t
def fBi (t : ℚ) : ℚ :=
  if t ≤ 1/2 then t else if t ≤ 5/8 then 2*t-1/2 else if t ≤ 3/4 then t+1/8 else if t ≤ 1 then (t+1)/2 else t

lemma fA_fAi (t : ℚ) : fA (fAi t) = t := by
  unfold fA fAi; split_ifs <;> linarith
lemma fAi_fA (t : ℚ) : fAi (fA t) = t := by
  unfold fA fAi; split_ifs <;> linarith
lemma fB_fBi (t : ℚ) : fB (fBi t) = t := by
  unfold fB fBi; split_ifs <;> linarith
lemma fBi_fB (t : ℚ) : fBi (fB t) = t := by
  unfold fB fBi; split_ifs <;> linarith

lemma fA_mono : StrictMono fA := by
  intro s t h; unfold fA; split_ifs <;> linarith
lemma fAi_mono : StrictMono fAi := by
  intro s t h; unfold fAi; split_ifs <;> linarith
lemma fB_mono : StrictMono fB := by
  intro s t h; unfold fB; split_ifs <;> linarith
lemma fBi_mono : StrictMono fBi := by
  intro s t h; unfold fBi; split_ifs <;> linarith

def A : Perm ℚ := ⟨fA, fAi, fAi_fA, fA_fAi⟩
def B : Perm ℚ := ⟨fB, fBi, fBi_fB, fB_fBi⟩

lemma A_apply (t : ℚ) : A t = fA t := rfl
lemma Ai_apply (t : ℚ) : A⁻¹ t = fAi t := rfl
lemma B_apply (t : ℚ) : B t = fB t := rfl
lemma Bi_apply (t : ℚ) : B⁻¹ t = fBi t := rfl

lemma P_fix (s : ℚ) (h : 3/4 ≤ s) : fA (fBi s) = s := by
  unfold fA fBi; split_ifs <;> linarith
lemma P_lt (s : ℚ) (h : s < 3/4) : fA (fBi s) < 3/4 := by
  unfold fA fBi; split_ifs <;> linarith

lemma comm_of (C : Perm ℚ) (hmono : Monotone C) (hfix : ∀ t ≤ 3/4, C t = t) :
    (A * B⁻¹) * C = C * (A * B⁻¹) := by
  ext t
  simp only [Perm.mul_apply, A_apply, Bi_apply]
  by_cases ht : 3/4 ≤ t
  · have h1 : 3/4 ≤ C t := by
      have := hmono ht; rw [hfix _ le_rfl] at this; exact this
    rw [P_fix _ h1, P_fix _ ht]
  · rw [not_le] at ht
    rw [hfix _ ht.le, hfix _ (P_lt _ ht).le]

lemma fA_le_half (t : ℚ) (h : t ≤ 3/4) : fA t ≤ 1/2 := by
  unfold fA; split_ifs <;> linarith
lemma fB_fix (t : ℚ) (h : t ≤ 1/2) : fB t = t := by
  unfold fB; rw [if_pos h]
lemma C_fix (t : ℚ) (h : t ≤ 3/4) : fAi (fB (fA t)) = t := by
  rw [fB_fix _ (fA_le_half t h), fAi_fA]
lemma fA_le (t : ℚ) (h : t ≤ 7/8) : fA t ≤ 3/4 := by
  unfold fA; split_ifs <;> linarith

lemma comm_lem {G : Type*} [Group G] (P C : G) (h : P * C = C * P) : P * C * P⁻¹ * C⁻¹ = 1 := by
  rw [h]; group

def gens : Fin 2 → Perm ℚ := ![A, B]

lemma rels_ok : ∀ r ∈ ({comm (a * b⁻¹) (a⁻¹ * b * a), comm (a * b⁻¹) (a⁻¹ ^ 2 * b * a ^ 2)} :
    Set (FreeGroup (Fin 2))), FreeGroup.lift gens r = 1 := by
  have hP : FreeGroup.lift gens (a * b⁻¹) = A * B⁻¹ := by simp [a, b, gens]
  rintro r (rfl | rfl)
  · have hC : FreeGroup.lift gens (a⁻¹ * b * a) = A⁻¹ * B * A := by simp [a, b, gens]
    simp only [comm, map_mul, map_inv, hP, hC]
    apply comm_lem
    apply comm_of
    · intro s t h
      simp only [Perm.mul_apply, A_apply, Ai_apply, B_apply]
      exact fAi_mono.monotone (fB_mono.monotone (fA_mono.monotone h))
    · intro t ht
      simp only [Perm.mul_apply, A_apply, Ai_apply, B_apply]
      exact C_fix t ht
  · have hC : FreeGroup.lift gens (a⁻¹ ^ 2 * b * a ^ 2) = A⁻¹ * (A⁻¹ * B * A) * A := by
      simp [a, b, gens, pow_two, mul_assoc]
    simp only [comm, map_mul, map_inv, hP, hC]
    apply comm_lem
    apply comm_of
    · intro s t h
      simp only [Perm.mul_apply, A_apply, Ai_apply, B_apply]
      exact fAi_mono.monotone (fAi_mono.monotone (fB_mono.monotone
        (fA_mono.monotone (fA_mono.monotone h))))
    · intro t ht
      simp only [Perm.mul_apply, A_apply, Ai_apply, B_apply]
      rw [C_fix _ (fA_le t (by linarith)), fAi_fA]

def φ : ThompsonF →* Perm ℚ := PresentedGroup.toGroup rels_ok

def g0 : ThompsonF := PresentedGroup.of 0
def g1 : ThompsonF := PresentedGroup.of 1

def x : ℕ → ThompsonF
  | 0 => g0
  | 1 => g1
  | (n+2) => g0⁻¹ * x (n+1) * g0

lemma x_succ (n : ℕ) (hn : 1 ≤ n) : x (n+1) = g0⁻¹ * x n * g0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rfl

lemma commute_of_comm {G : Type*} [Group G] (P C : G) (h : P * C * P⁻¹ * C⁻¹ = 1) : P * C = C * P := by
  calc P * C = (P * C * P⁻¹ * C⁻¹) * (C * P) := by group
    _ = C * P := by rw [h, one_mul]

lemma hr1 : (g0 * g1⁻¹) * x 2 = x 2 * (g0 * g1⁻¹) := by
  apply commute_of_comm
  have := PresentedGroup.one_of_mem (rels := ({comm (a * b⁻¹) (a⁻¹ * b * a),
    comm (a * b⁻¹) (a⁻¹ ^ 2 * b * a ^ 2)} : Set (FreeGroup (Fin 2)))) (Set.mem_insert _ _)
  exact this

lemma hr2 : (g0 * g1⁻¹) * x 3 = x 3 * (g0 * g1⁻¹) := by
  apply commute_of_comm
  have := PresentedGroup.one_of_mem (rels := ({comm (a * b⁻¹) (a⁻¹ * b * a),
    comm (a * b⁻¹) (a⁻¹ ^ 2 * b * a ^ 2)} : Set (FreeGroup (Fin 2))))
    (Set.mem_insert_of_mem _ rfl)
  exact this

lemma conj_g1 (C : ThompsonF) (h : (g0 * g1⁻¹) * C = C * (g0 * g1⁻¹)) :
    g1⁻¹ * C * g1 = g0⁻¹ * C * g0 := by
  calc g1⁻¹ * C * g1 = g0⁻¹ * ((g0 * g1⁻¹) * C) * g1 := by group
    _ = g0⁻¹ * (C * (g0 * g1⁻¹)) * g1 := by rw [h]
    _ = g0⁻¹ * C * g0 := by group

lemma P12 : (x 1)⁻¹ * x 2 * x 1 = x 3 := by
  rw [x_succ 2 (by norm_num)]; exact conj_g1 _ hr1
lemma P13 : (x 1)⁻¹ * x 3 * x 1 = x 4 := by
  rw [x_succ 3 (by norm_num)]; exact conj_g1 _ hr2

lemma Pshift (i n : ℕ) (hi : 1 ≤ i) (hn : 1 ≤ n) (h : (x i)⁻¹ * x n * x i = x (n+1)) :
    (x (i+1))⁻¹ * x (n+1) * x (i+1) = x (n+2) := by
  rw [x_succ i hi, x_succ n hn, x_succ (n+1) (by omega), ← h]; group

lemma Pone_k (k m : ℕ) (h : (x 1)⁻¹ * x (m+1) * x 1 = x (m+2)) :
    (x (k+1))⁻¹ * x (m+k+1) * x (k+1) = x (m+k+2) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := Pshift (k+1) (m+k+1) (by omega) (by omega) ih
    rw [show m + (k+1) + 1 = m+k+1+1 by omega, show m + (k+1) + 2 = m+k+1+2 by omega]
    exact this

lemma P1 : ∀ m, 2 ≤ m → (x 1)⁻¹ * x m * x 1 = x (m+1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases (show m = 2 ∨ m = 3 ∨ 4 ≤ m by omega) with rfl | rfl | h4
    · exact P12
    · exact P13
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 4 := ⟨m - 4, by omega⟩
      -- x_m = x2⁻¹ x_{m-1} x2
      have hA : (x 2)⁻¹ * x (j+3) * x 2 = x (j+4) := by
        have := Pone_k 1 (j+1) (ih (j+2) (by omega) (by omega))
        simpa [show j + 1 + 1 + 1 = j + 3 by omega, show j+1+1+2 = j+4 by omega] using this
      have hB : (x 3)⁻¹ * x (j+4) * x 3 = x (j+5) := by
        have := Pone_k 2 (j+1) (ih (j+2) (by omega) (by omega))
        simpa [show j + 1 + 2 + 1 = j + 4 by omega, show j+1+2+2 = j+5 by omega] using this
      have hC : (x 1)⁻¹ * x (j+3) * x 1 = x (j+4) := ih (j+3) (by omega) (by omega)
      have h21 : x 2 * x 1 = x 1 * x 3 := by rw [← P12]; group
      calc (x 1)⁻¹ * x (j+4) * x 1 = (x 2 * x 1)⁻¹ * x (j+3) * (x 2 * x 1) := by rw [← hA]; group
        _ = (x 1 * x 3)⁻¹ * x (j+3) * (x 1 * x 3) := by rw [h21]
        _ = (x 3)⁻¹ * ((x 1)⁻¹ * x (j+3) * x 1) * x 3 := by group
        _ = x (j+4+1) := by rw [hC, hB]

lemma Prel (i n : ℕ) (h : i < n) : (x i)⁻¹ * x n * x i = x (n+1) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [x_succ n (by omega)]; rfl
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + k + 2 := ⟨n - k - 2, by omega⟩
    have := Pone_k k (m+1) (P1 (m+1+1) (by omega))
    simpa [show m + 1 + k + 1 = m + k + 2 by omega, show m+1+k+2 = m+k+2+1 by omega] using this

def pr (L : List ℕ) : ThompsonF := (L.map x).prod

@[simp] lemma pr_nil : pr [] = 1 := rfl
@[simp] lemma pr_cons (i : ℕ) (L : List ℕ) : pr (i :: L) = x i * pr L := by simp [pr]
lemma pr_append (L M : List ℕ) : pr (L ++ M) = pr L * pr M := by simp [pr]

lemma neg_step : ∀ (L : List ℕ) (k : ℕ), ∃ L1 L2, (x k)⁻¹ * pr L = pr L1 * (pr L2)⁻¹ := by
  intro L
  induction L with
  | nil => intro k; exact ⟨[], [k], by simp⟩
  | cons i L ih =>
    intro k
    rcases lt_trichotomy i k with hik | rfl | hki
    · obtain ⟨L1, L2, h⟩ := ih (k+1)
      refine ⟨i :: L1, L2, ?_⟩
      have hr := Prel i k hik
      have e : (x k)⁻¹ * x i = x i * (x (k+1))⁻¹ := by rw [← hr]; group
      simp only [pr_cons]
      rw [← mul_assoc, e, mul_assoc, h]; simp only [mul_assoc]
    · exact ⟨L, [], by simp⟩
    · obtain ⟨L1, L2, h⟩ := ih k
      refine ⟨(i+1) :: L1, L2, ?_⟩
      have hr := Prel k i hki
      have e : (x k)⁻¹ * x i = x (i+1) * (x k)⁻¹ := by rw [← hr]; group
      simp only [pr_cons]
      rw [← mul_assoc, e, mul_assoc, h]; simp only [mul_assoc]

lemma of_eq_x (i : Fin 2) : (PresentedGroup.of i : ThompsonF) = x i.val := by
  fin_cases i <;> rfl

lemma frac_form (g : ThompsonF) : ∃ L1 L2, g = pr L1 * (pr L2)⁻¹ := by
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of : Fin 2 → ThompsonF)) := by
    rw [PresentedGroup.closure_range_of]; trivial
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨[], [], by simp⟩
  | mul_left y hy z _ ih =>
    obtain ⟨i, rfl⟩ := hy
    obtain ⟨L1, L2, h⟩ := ih
    exact ⟨i.val :: L1, L2, by rw [h, of_eq_x, pr_cons]; simp only [mul_assoc]⟩
  | inv_mul_cancel y hy z _ ih =>
    obtain ⟨i, rfl⟩ := hy
    obtain ⟨L1, L2, h⟩ := ih
    obtain ⟨M1, M2, h'⟩ := neg_step L1 i.val
    refine ⟨M1, L2 ++ M2, ?_⟩
    rw [h, of_eq_x, ← mul_assoc, h', pr_append, mul_inv_rev]; simp only [mul_assoc]

lemma ins : ∀ L : List ℕ, L.Pairwise (· ≤ ·) → ∀ i, ∃ L', L'.Pairwise (· ≤ ·) ∧
    pr L' = x i * pr L ∧ ∀ y ∈ L', i ≤ y ∨ y ∈ L := by
  intro L
  induction L with
  | nil => intro _ i; exact ⟨[i], by simp, by simp, by simp⟩
  | cons j L ih =>
    intro hs i
    rw [List.pairwise_cons] at hs
    rcases le_or_gt i j with hij | hji
    · refine ⟨i :: j :: L, ?_, by simp, ?_⟩
      · rw [List.pairwise_cons, List.pairwise_cons]
        refine ⟨?_, hs.1, hs.2⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hij
        · exact le_trans hij (hs.1 y hy)
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · left; exact le_rfl
        · right; exact hy
    · obtain ⟨L'', hs'', hp'', hm''⟩ := ih hs.2 (i+1)
      refine ⟨j :: L'', ?_, ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨?_, hs''⟩
        intro y hy
        rcases hm'' y hy with h | h
        · omega
        · exact hs.1 y h
      · have hr := Prel j i hji
        have e : x j * x (i+1) = x i * x j := by rw [← hr]; group
        rw [pr_cons, hp'', ← mul_assoc, e, pr_cons]; simp only [mul_assoc]
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · right; exact List.mem_cons_self
        · rcases hm'' y hy with h | h
          · left; omega
          · right; exact List.mem_cons_of_mem _ h

lemma sort_ex : ∀ L : List ℕ, ∃ L', L'.Pairwise (· ≤ ·) ∧ pr L' = pr L := by
  intro L
  induction L with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons i L ih =>
    obtain ⟨S, hS, hp⟩ := ih
    obtain ⟨L', h1, h2, _⟩ := ins S hS i
    exact ⟨L', h1, by rw [h2, hp, pr_cons]⟩


lemma φ_g0 : φ g0 = A := PresentedGroup.toGroup.of rels_ok
lemma φ_g1 : φ g1 = B := PresentedGroup.toGroup.of rels_ok

lemma φx0 (t : ℚ) : φ (x 0) t = fA t := by
  show φ g0 t = fA t; rw [φ_g0]; rfl
lemma φx1 (t : ℚ) : φ (x 1) t = fB t := by
  show φ g1 t = fB t; rw [φ_g1]; rfl
lemma φxs (n : ℕ) (t : ℚ) : φ (x (n+2)) t = fAi (φ (x (n+1)) (fA t)) := by
  show φ (g0⁻¹ * x (n+1) * g0) t = _
  rw [map_mul, map_mul, map_inv, φ_g0]; rfl

def q (n : ℕ) : ℚ := 1 - 1/2^n

lemma fA_le_self (t : ℚ) : fA t ≤ t := by unfold fA; split_ifs <;> linarith
lemma fB_le_self (t : ℚ) : fB t ≤ t := by unfold fB; split_ifs <;> linarith

lemma fA_le_q (v t : ℚ) (hv : 0 < v) (hv4 : v ≤ 1/4) (ht : t ≤ 1 - v) : fA t ≤ 1 - 2*v := by
  unfold fA; split_ifs <;> linarith
lemma fA_in (v t : ℚ) (hv : 0 < v) (hv4 : v ≤ 1/4) (h1 : 1 - v < t) (h2 : t < 1) :
    1 - 2*v < fA t ∧ fA t < 1 := by
  unfold fA; split_ifs <;> constructor <;> linarith

structure Good (g : ℚ → ℚ) (n : ℕ) : Prop where
  dec : ∀ t, g t ≤ t
  mono : Monotone g
  fix : ∀ t, t ≤ q n → g t = t
  strict : ∀ t, q n < t → t < 1 → g t < t

lemma good : ∀ n, Good (φ (x n)) n
  | 0 => by
    refine ⟨fun t => ?_, fun s t h => ?_, fun t ht => ?_, fun t h1 h2 => ?_⟩ <;>
      simp only [φx0, q, pow_zero] at * <;> [exact fA_le_self t; exact fA_mono.monotone h; skip; skip]
    · unfold fA; rw [if_pos (by linarith)]
    · unfold fA; split_ifs <;> linarith
  | 1 => by
    refine ⟨fun t => ?_, fun s t h => ?_, fun t ht => ?_, fun t h1 h2 => ?_⟩ <;>
      simp only [φx1, q, pow_one] at * <;> [exact fB_le_self t; exact fB_mono.monotone h; skip; skip]
    · unfold fB; rw [if_pos (by linarith)]
    · unfold fB; split_ifs <;> linarith
  | (n+2) => by
    have ih := good (n+1)
    set v : ℚ := 1/2^(n+2) with hvdef
    have hv : 0 < v := by positivity
    have hv4 : v ≤ 1/4 := by
      rw [hvdef, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (4:ℚ) ≤ 2^(n+2) := by
        rw [pow_succ, pow_succ]; nlinarith [one_le_pow₀ (show (1:ℚ) ≤ 2 by norm_num) (n := n)]
      linarith
    have hq1 : q (n+1) = 1 - 2*v := by
      simp only [q, hvdef, pow_succ]; field_simp
    have hq2 : q (n+2) = 1 - v := by simp only [q, hvdef]
    refine ⟨fun t => ?_, fun s t h => ?_, fun t ht => ?_, fun t h1 h2 => ?_⟩ <;> simp only [φxs] at *
    · calc fAi (φ (x (n+1)) (fA t)) ≤ fAi (fA t) := fAi_mono.monotone (ih.dec _)
        _ = t := fAi_fA t
    · exact fAi_mono.monotone (ih.mono (fA_mono.monotone h))
    · rw [hq2] at ht
      rw [ih.fix _ (by rw [hq1]; exact fA_le_q v t hv hv4 ht), fAi_fA]
    · rw [hq2] at h1
      obtain ⟨a1, a2⟩ := fA_in v t hv hv4 h1 h2
      calc fAi (φ (x (n+1)) (fA t)) < fAi (fA t) := fAi_mono (ih.strict _ (by rw [hq1]; exact a1) a2)
        _ = t := fAi_fA t

lemma φpr (i : ℕ) (L : List ℕ) (t : ℚ) : φ (pr (i :: L)) t = φ (x i) (φ (pr L) t) := by
  rw [pr_cons, map_mul]; rfl

lemma dec_pr : ∀ (L : List ℕ) (t : ℚ), φ (pr L) t ≤ t
  | [], t => by simp
  | (i :: L), t => by
    rw [φpr]; exact le_trans ((good i).mono (dec_pr L t)) ((good i).dec t)

lemma q_mono {j k : ℕ} (h : j ≤ k) : q j ≤ q k := by
  unfold q; linarith [one_div_pow_le_one_div_pow_of_le (show (1:ℚ) ≤ 2 by norm_num) h]

lemma q_lt (j : ℕ) : q j < q (j+1) := by
  unfold q
  have h0 : (0:ℚ) < 1/2^(j+1) := by positivity
  have e : (1:ℚ)/2^j = 2 * (1/2^(j+1)) := by rw [pow_succ]; field_simp
  linarith

lemma q_lt_one (j : ℕ) : q j < 1 := by
  unfold q; have : (0:ℚ) < 1/2^j := by positivity
  linarith

lemma fix_pr (j : ℕ) : ∀ (L : List ℕ), (∀ k ∈ L, j ≤ k) → ∀ t, t ≤ q j → φ (pr L) t = t
  | [], _, t, _ => by simp
  | (i :: L), h, t, ht => by
    rw [φpr, fix_pr j L (fun k hk => h k (List.mem_cons_of_mem _ hk)) t ht]
    exact (good i).fix t (le_trans ht (q_mono (h i List.mem_cons_self)))

lemma strict_pr (i : ℕ) (L : List ℕ) (t : ℚ) (h1 : q i < t) (h2 : t < 1) :
    φ (pr (i :: L)) t < t := by
  rw [φpr]
  exact lt_of_le_of_lt ((good i).mono (dec_pr L t)) ((good i).strict t h1 h2)

def InX (t : ℚ) : Prop := ∃ g : ThompsonF, φ g (1/2) = t

lemma InX_smul (g : ThompsonF) {t : ℚ} (h : InX t) : InX (φ g t) := by
  obtain ⟨g', rfl⟩ := h
  exact ⟨g * g', by rw [map_mul]; rfl⟩

lemma InX_q : ∀ k, InX (q (k+1))
  | 0 => ⟨1, by simp [q]; norm_num⟩
  | (k+1) => by
    obtain ⟨g, hg⟩ := InX_q k
    refine ⟨g0⁻¹ * g, ?_⟩
    rw [map_mul, Perm.mul_apply, hg, map_inv, φ_g0, Ai_apply]
    have : (0:ℚ) < 1/2^(k+1) := by positivity
    have h1 : (1:ℚ)/2^(k+1) ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [one_le_pow₀ (show (1:ℚ) ≤ 2 by norm_num) (n := k), pow_succ (2:ℚ) k]
    have e : (1:ℚ)/2^(k+1+1) = (1/2^(k+1))/2 := by rw [pow_succ (2:ℚ) (k+1)]; field_simp
    unfold q; rw [e]
    generalize (1:ℚ)/2^(k+1) = w at *
    unfold fAi; split_ifs <;> linarith

lemma inj : ∀ (L M : List ℕ), L.Pairwise (· ≤ ·) → M.Pairwise (· ≤ ·) →
    (∀ t, InX t → φ (pr L) t = φ (pr M) t) → L = M
  | [], [], _, _, _ => rfl
  | [], (j :: M), _, _, h => by
    exfalso
    have := h _ (InX_q j)
    have h2 := strict_pr j M (q (j+1)) (q_lt j) (q_lt_one _)
    rw [pr_nil, map_one, Perm.one_apply] at this; linarith
  | (i :: L), [], _, _, h => by
    exfalso
    have := h _ (InX_q i)
    have h2 := strict_pr i L (q (i+1)) (q_lt i) (q_lt_one _)
    rw [pr_nil, map_one, Perm.one_apply] at this; linarith
  | (i :: L), (j :: M), hL, hM, h => by
    rw [List.pairwise_cons] at hL hM
    rcases lt_trichotomy i j with hij | rfl | hji
    · exfalso
      have := h _ (InX_q i)
      have h2 := strict_pr i L (q (i+1)) (q_lt i) (q_lt_one _)
      rw [fix_pr j (j :: M) (by
        intro k hk; rcases List.mem_cons.1 hk with rfl | hk
        · exact le_rfl
        · exact hM.1 k hk) _ (q_mono hij)] at this
      linarith
    · congr 1
      apply inj L M hL.2 hM.2
      intro t ht
      have := h t ht
      rw [φpr, φpr] at this
      exact (φ (x i)).injective this
    · exfalso
      have := h _ (InX_q j)
      have h2 := strict_pr j M (q (j+1)) (q_lt j) (q_lt_one _)
      rw [fix_pr i (i :: L) (by
        intro k hk; rcases List.mem_cons.1 hk with rfl | hk
        · exact le_rfl
        · exact hL.1 k hk) _ (q_mono hji)] at this
      linarith

abbrev Xs : Type := {t : ℚ // InX t}

instance act : MulAction ThompsonF Xs where
  smul g y := ⟨φ g y.1, InX_smul g y.2⟩
  one_smul y := Subtype.ext (by show φ 1 y.1 = y.1; rw [map_one]; rfl)
  mul_smul g h y := Subtype.ext (by show φ (g * h) y.1 = φ g (φ h y.1); rw [map_mul]; rfl)

lemma smul_val (g : ThompsonF) (y : Xs) : (g • y).1 = φ g y.1 := rfl

lemma faithful : FaithfulSMul ThompsonF Xs := by
  constructor
  intro m1 m2 h
  obtain ⟨L1, L2, hg⟩ := frac_form (m2⁻¹ * m1)
  obtain ⟨S1, hS1, hp1⟩ := sort_ex L1
  obtain ⟨S2, hS2, hp2⟩ := sort_ex L2
  have key : S1 = S2 := by
    apply inj S1 S2 hS1 hS2
    intro t ht
    rw [hp1, hp2]
    set u := φ (pr L2) t
    have hu := congrArg Subtype.val (h ⟨u, InX_smul _ ht⟩)
    simp only [smul_val] at hu
    have e1 : φ (m2⁻¹ * m1) u = u := by
      rw [map_mul, Perm.mul_apply, hu, map_inv]; simp
    rw [hg, map_mul, Perm.mul_apply, map_inv] at e1
    have : (φ (pr L2))⁻¹ u = t := by simp [u]
    rw [this] at e1; exact e1
  have : m2⁻¹ * m1 = 1 := by rw [hg, ← hp1, ← hp2, key, mul_inv_cancel]
  calc m1 = m2 * (m2⁻¹ * m1) := by group
    _ = m2 := by rw [this, mul_one]

lemma trans : MulAction.IsPretransitive ThompsonF Xs := by
  constructor
  rintro ⟨s, g1, rfl⟩ ⟨t, g2, rfl⟩
  refine ⟨g2 * g1⁻¹, Subtype.ext ?_⟩
  rw [smul_val]; show φ (g2 * g1⁻¹) (φ g1 (1/2)) = φ g2 (1/2)
  rw [map_mul, Perm.mul_apply, map_inv]; simp

def N (t s : ℚ) : Prop := s ≠ t ∧ (s = fA t ∨ s = fAi t ∨ s = fB t ∨ s = fBi t)

lemma pigeon {a b c p r : ℚ} (ha : a = p ∨ a = r) (hb : b = p ∨ b = r) (hc : c = p ∨ c = r)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp_all

lemma two1 (t s : ℚ) (h0 : ¬ (1/2 < t ∧ t < 7/8)) (hs : N t s) : s = fA t ∨ s = fAi t := by
  rw [not_and_or, not_lt, not_lt] at h0
  obtain ⟨hne, h4⟩ := hs
  rcases h4 with rfl | rfl | rfl | rfl
  · left; rfl
  · right; rfl
  · rcases h0 with h | h <;> unfold fA fB at * <;> split_ifs at * <;> first | (left; linarith) | (exfalso; apply hne; linarith) | (exfalso; linarith)
  · rcases h0 with h | h <;> unfold fAi fBi at * <;> split_ifs at * <;> first | (right; linarith) | (exfalso; apply hne; linarith) | (exfalso; linarith)

lemma two2 (t s : ℚ) (ht : 3/4 ≤ t) (hs : N t s) (h2 : s < 7/8) : s = fA t ∨ s = fB t := by
  obtain ⟨hne, h4⟩ := hs
  rcases h4 with rfl | rfl | rfl | rfl
  · left; rfl
  · unfold fAi at *; split_ifs at * <;> first | (exfalso; apply hne; linarith)
  · right; rfl
  · unfold fBi at *; split_ifs at * <;> first | (exfalso; apply hne; linarith)

lemma two3 (t s : ℚ) (ht : 1/2 < t) (ht' : t < 3/4) (hs : N t s) (h1 : 1/2 < s) (h2 : s < 3/4) :
    s = fB t ∨ s = fBi t := by
  obtain ⟨hne, h4⟩ := hs
  rcases h4 with rfl | rfl | rfl | rfl
  · unfold fA at *; split_ifs at * <;> first | (exfalso; apply hne; linarith)
  · unfold fAi at *; split_ifs at * <;> first | (exfalso; apply hne; linarith)
  · left; rfl
  · right; rfl

lemma K1 {t a b c : ℚ} (ha : N t a) (hb : N t b) (hc : N t c) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : 1/2 < t ∧ t < 7/8 := by
  by_contra h
  exact pigeon (two1 t a h ha) (two1 t b h hb) (two1 t c h hc) hab hac hbc

lemma K2 {t a b c : ℚ} (ha : N t a) (hb : N t b) (hc : N t c) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha' : a < 7/8) (hb' : b < 7/8) (hc' : c < 7/8) : t < 3/4 := by
  by_contra h; rw [not_lt] at h
  exact pigeon (two2 t a h ha ha') (two2 t b h hb hb') (two2 t c h hc hc') hab hac hbc

lemma K3 {t a b c : ℚ} (ht : 1/2 < t) (ht' : t < 3/4) (ha : N t a) (hb : N t b) (hc : N t c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha' : 1/2 < a ∧ a < 3/4) (hb' : 1/2 < b ∧ b < 3/4)
    (hc' : 1/2 < c ∧ c < 3/4) : False :=
  pigeon (two3 t a ht ht' ha ha'.1 ha'.2) (two3 t b ht ht' hb hb'.1 hb'.2)
    (two3 t c ht ht' hc hc'.1 hc'.2) hab hac hbc

lemma N_of_adj {y z : Xs} (h : (schreier Xs).Adj y z) : N y.1 z.1 := by
  rw [schreier, SimpleGraph.fromRel_adj] at h
  obtain ⟨hne, h⟩ := h
  have hne' : z.1 ≠ y.1 := fun e => hne (Subtype.ext e).symm
  refine ⟨hne', ?_⟩
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [smul_val]
    fin_cases i
    · left; show φ g0 y.1 = _; rw [φ_g0]; rfl
    · right; right; left; show φ g1 y.1 = _; rw [φ_g1]; rfl
  · rw [smul_val]
    fin_cases i
    · right; left; show z.1 = fAi (φ g0 z.1); rw [φ_g0, A_apply, fAi_fA]
    · right; right; right; show z.1 = fBi (φ g1 z.1); rw [φ_g1, B_apply, fBi_fB]

lemma tree_adj (u : List Bool) (c : Bool) : binTree.Adj u (u ++ [c]) := by
  rw [binTree, SimpleGraph.fromRel_adj]
  refine ⟨fun h => ?_, Or.inl ⟨c, rfl⟩⟩
  have := congrArg List.length h; simp at this

lemma noTree (f : binTree →g schreier Xs) (hf : Function.Injective f) : False := by
  obtain ⟨g, hg⟩ : ∃ g : List Bool → ℚ, g = fun v => (f v).1 := ⟨_, rfl⟩
  have gi : Function.Injective g := fun u v h => hf (Subtype.ext (by subst hg; exact h))
  have down : ∀ u c, N (g (u ++ [c])) (g u) := fun u c => by
    subst hg; exact N_of_adj (f.map_adj (tree_adj u c).symm)
  have up : ∀ u c, N (g u) (g (u ++ [c])) := fun u c => by
    subst hg; exact N_of_adj (f.map_adj (tree_adj u c))
  have ne1 : ∀ u c d, g u ≠ g (u ++ [c] ++ [d]) := by
    intro u c d h; have := congrArg List.length (gi h); simp at this
  have ne2 : ∀ v, g (v ++ [false]) ≠ g (v ++ [true]) := by
    intro v h; have := gi h; simp at this
  have R1 : ∀ u c, 1/2 < g (u ++ [c]) ∧ g (u ++ [c]) < 7/8 := fun u c =>
    K1 (down u c) (up _ false) (up _ true) (ne1 u c false) (ne1 u c true) (ne2 _)
  have R2 : ∀ u c d, 1/2 < g (u ++ [c] ++ [d]) ∧ g (u ++ [c] ++ [d]) < 3/4 := fun u c d =>
    ⟨(R1 _ d).1, K2 (down _ d) (up _ false) (up _ true) (ne1 _ d false) (ne1 _ d true) (ne2 _)
      (R1 u c).2 (R1 _ false).2 (R1 _ true).2⟩
  have hv : 1/2 < g [true, true, true] ∧ g [true, true, true] < 3/4 := R2 [true] true true
  have ha : 1/2 < g [true, true] ∧ g [true, true] < 3/4 := R2 [] true true
  have hb : 1/2 < g [true, true, true, false] ∧ g [true, true, true, false] < 3/4 :=
    R2 [true, true] true false
  have hc : 1/2 < g [true, true, true, true] ∧ g [true, true, true, true] < 3/4 :=
    R2 [true, true] true true
  have na : N (g [true, true, true]) (g [true, true]) := down [true, true] true
  have nb : N (g [true, true, true]) (g [true, true, true, false]) := up [true, true, true] false
  have nc : N (g [true, true, true]) (g [true, true, true, true]) := up [true, true, true] true
  have d1 : g [true, true] ≠ g [true, true, true, false] := fun h => by
    have := gi h; simp at this
  have d2 : g [true, true] ≠ g [true, true, true, true] := fun h => by
    have := gi h; simp at this
  have d3 : g [true, true, true, false] ≠ g [true, true, true, true] := fun h => by
    have := gi h; simp at this
  exact K3 hv.1 hv.2 na nb nc d1 d2 d3 ha hb hc

end OMA.S_mo_130216.Pf

theorem OMA.solution : type_of% @OMA.S_mo_130216.main := by
  refine ⟨OMA.S_mo_130216.Pf.Xs, OMA.S_mo_130216.Pf.act, OMA.S_mo_130216.Pf.faithful,
    OMA.S_mo_130216.Pf.trans, ?_⟩
  rintro ⟨f, hf⟩
  exact OMA.S_mo_130216.Pf.noTree f hf
