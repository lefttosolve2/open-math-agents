import OMAStatements.S_oeis_a358035
import Mathlib

namespace OMA.A358035Proof

open OMA.S_oeis_a358035

private lemma mag_nonneg (z : ℤ) : 0 ≤ mag z := by
  unfold mag
  omega

private lemma mag_eq_of_nonneg {z : ℤ} (h : 0 ≤ z) : mag z = z := by
  unfold mag
  omega

private lemma mag_eq_of_neg {z : ℤ} (h : z < 0) : mag z = -z - 1 := by
  unfold mag
  omega

private def r (p : ℤ × ℤ) : ℕ := (mag p.1 + mag p.2 + 1).toNat

private lemma r_coe (p : ℤ × ℤ) : (r p : ℤ) = mag p.1 + mag p.2 + 1 := by
  unfold r
  have h1 := mag_nonneg p.1
  have h2 := mag_nonneg p.2
  omega

private lemma r_pos (p : ℤ × ℤ) : 1 ≤ r p := by
  have h := r_coe p
  have h1 := mag_nonneg p.1
  have h2 := mag_nonneg p.2
  omega

private def inPairA (p : ℤ × ℤ) : Bool := (decide (0 ≤ p.1)) == (decide (0 ≤ p.2))

private lemma taxi_nonneg (u v : ℤ × ℤ) : 0 ≤ taxi u v := by
  unfold taxi
  positivity

private lemma taxi_triangle (u v w : ℤ × ℤ) : taxi u w ≤ taxi u v + taxi v w := by
  unfold taxi
  have h1 : |u.1 - w.1| ≤ |u.1 - v.1| + |v.1 - w.1| := by
    have := abs_add_le (u.1 - v.1) (v.1 - w.1)
    simpa [sub_add_sub_cancel] using this
  have h2 : |u.2 - w.2| ≤ |u.2 - v.2| + |v.2 - w.2| := by
    have := abs_add_le (u.2 - v.2) (v.2 - w.2)
    simpa [sub_add_sub_cancel] using this
  linarith

private lemma abs_sub_le_mag (a b : ℤ) : |a - b| ≤ mag a + mag b + 1 := by
  simp only [mag, abs_eq_max_neg]
  omega

private lemma abs_sub_le_mag_same_sign (a b : ℤ) (h : (0 ≤ a ↔ 0 ≤ b)) :
    |a - b| ≤ mag a + mag b := by
  simp only [mag, abs_eq_max_neg]
  omega

private lemma abs_sub_eq_mag_opp_sign (a b : ℤ) (h : (0 ≤ a ∧ b < 0) ∨ (a < 0 ∧ 0 ≤ b)) :
    |a - b| = mag a + mag b + 1 := by
  simp only [mag, abs_eq_max_neg]
  omega

private lemma taxi_le_r_add (u v : ℤ × ℤ) : taxi u v ≤ (r u : ℤ) + (r v : ℤ) := by
  rw [r_coe, r_coe, taxi]
  have h1 := abs_sub_le_mag u.1 v.1
  have h2 := abs_sub_le_mag u.2 v.2
  omega

private lemma taxi_le_r_add_sub_one {u v : ℤ × ℤ} (h : inPairA u ≠ inPairA v) :
    taxi u v + 1 ≤ (r u : ℤ) + (r v : ℤ) := by
  rw [r_coe, r_coe, taxi]
  unfold inPairA at h
  have h1 := abs_sub_le_mag u.1 v.1
  have h2 := abs_sub_le_mag u.2 v.2
  by_cases hx : (0 ≤ u.1 ↔ 0 ≤ v.1)
  · have h1' := abs_sub_le_mag_same_sign u.1 v.1 hx
    omega
  · have hy : (0 ≤ u.2 ↔ 0 ≤ v.2) := by
      by_cases hu1 : 0 ≤ u.1 <;> by_cases hv1 : 0 ≤ v.1 <;>
        by_cases hu2 : 0 ≤ u.2 <;> by_cases hv2 : 0 ≤ v.2 <;> simp_all <;> omega
    have h2' := abs_sub_le_mag_same_sign u.2 v.2 hy
    omega

-- Part 1: graph distance equals taxicab distance

private lemma taxi_le_walk_length {n : ℕ} {u v : V n} (p : (graph n).Walk u v) :
    taxi u.val v.val ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp [taxi]
  | cons hadj p' ih =>
    rename_i a b c
    have hstep : taxi a.val b.val = 1 := hadj
    have htri := taxi_triangle a.val b.val c.val
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma exists_step {n : ℕ} (u v : V n) (hne : u ≠ v) :
    ∃ w : V n, (graph n).Adj u w ∧ taxi w.val v.val + 1 = taxi u.val v.val := by
  rcases u with ⟨⟨ux, uy⟩, hu⟩
  rcases v with ⟨⟨vx, vy⟩, hv⟩
  have hne' : ux ≠ vx ∨ uy ≠ vy := by
    by_contra h
    push_neg at h
    apply hne
    ext <;> simp [h]
  by_cases h1 : ux < vx ∧ mag (ux + 1) + mag uy < (n : ℤ)
  · refine ⟨⟨(ux + 1, uy), h1.2⟩, ?_, ?_⟩
    · show taxi (ux, uy) (ux + 1, uy) = 1
      simp only [taxi, abs_eq_max_neg]; omega
    · simp only [taxi, abs_eq_max_neg]; omega
  · by_cases h2 : vx < ux ∧ mag (ux - 1) + mag uy < (n : ℤ)
    · refine ⟨⟨(ux - 1, uy), h2.2⟩, ?_, ?_⟩
      · show taxi (ux, uy) (ux - 1, uy) = 1
        simp only [taxi, abs_eq_max_neg]; omega
      · simp only [taxi, abs_eq_max_neg]; omega
    · by_cases h3 : uy < vy ∧ mag ux + mag (uy + 1) < (n : ℤ)
      · refine ⟨⟨(ux, uy + 1), h3.2⟩, ?_, ?_⟩
        · show taxi (ux, uy) (ux, uy + 1) = 1
          simp only [taxi, abs_eq_max_neg]; omega
        · simp only [taxi, abs_eq_max_neg]; omega
      · have h4 : vy < uy ∧ mag ux + mag (uy - 1) < (n : ℤ) := by
          unfold mag at hu hv h1 h2 h3 ⊢
          dsimp at hu hv
          omega
        refine ⟨⟨(ux, uy - 1), h4.2⟩, ?_, ?_⟩
        · show taxi (ux, uy) (ux, uy - 1) = 1
          simp only [taxi, abs_eq_max_neg]; omega
        · simp only [taxi, abs_eq_max_neg]; omega

private lemma exists_walk_of_taxi {n : ℕ} :
    ∀ d : ℕ, ∀ u v : V n, taxi u.val v.val = (d : ℤ) →
      ∃ p : (graph n).Walk u v, p.length = d
  | 0, u, v, h => by
    have heq : u = v := by
      simp only [taxi, abs_eq_max_neg] at h
      ext <;> omega
    subst heq
    exact ⟨.nil, rfl⟩
  | d + 1, u, v, h => by
    have hne : u ≠ v := by
      rintro rfl
      simp only [taxi, abs_eq_max_neg] at h
      omega
    obtain ⟨w, hadj, hw⟩ := exists_step u v hne
    have hwd : taxi w.val v.val = (d : ℤ) := by omega
    obtain ⟨p, hp⟩ := exists_walk_of_taxi d w v hwd
    exact ⟨.cons hadj p, by simp [hp]⟩

private lemma dist_eq_taxi (n : ℕ) (u v : V n) :
    ((graph n).dist u v : ℤ) = taxi u.val v.val := by
  have hnn := taxi_nonneg u.val v.val
  set d := (taxi u.val v.val).toNat with hd
  have hd_eq : taxi u.val v.val = (d : ℤ) := by omega
  obtain ⟨p, hp⟩ := exists_walk_of_taxi d u v hd_eq
  have hle : (graph n).dist u v ≤ d := by
    rw [← hp]
    exact SimpleGraph.dist_le p
  have hreach : (graph n).Reachable u v := ⟨p⟩
  obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
  have hge : taxi u.val v.val ≤ ((graph n).dist u v : ℤ) := by
    rw [← hq]
    exact taxi_le_walk_length q
  omega

-- Sum of r over all vertices of V n

private def diag (k : ℕ) : List (ℕ × ℕ) :=
  (List.range (k + 1)).map (fun a => (a, k - a))

private def tri : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => tri n ++ diag n

private lemma mem_diag {k : ℕ} {p : ℕ × ℕ} : p ∈ diag k ↔ p.1 + p.2 = k := by
  simp only [diag, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩
    dsimp; omega
  · intro h
    exact ⟨p.1, by omega, by ext <;> dsimp <;> omega⟩

private lemma nodup_diag (k : ℕ) : (diag k).Nodup := by
  unfold diag
  refine List.Nodup.map ?_ List.nodup_range
  intro a b h
  exact congrArg Prod.fst h

private lemma mem_tri {n : ℕ} {p : ℕ × ℕ} : p ∈ tri n ↔ p.1 + p.2 < n := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    simp only [tri, List.mem_append, ih, mem_diag]
    omega

private lemma nodup_tri (n : ℕ) : (tri n).Nodup := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [tri, List.nodup_append]
    refine ⟨ih, nodup_diag n, ?_⟩
    intro x hx y hy hxy
    rw [hxy] at hx
    rw [mem_tri] at hx
    rw [mem_diag] at hy
    omega

private lemma tri_succ_head (n : ℕ) : ∃ rest : List (ℕ × ℕ), tri (n + 1) = (0, 0) :: rest := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨rest, hr⟩ := ih
    refine ⟨rest ++ diag (n + 1), ?_⟩
    rw [tri, hr]
    rfl

private lemma sum_tri_r (n : ℕ) :
    3 * (8 * ((tri n).map (fun p => (p.1 + p.2 + 1 : ℤ))).sum) =
      8 * (n : ℤ) ^ 3 + 12 * (n : ℤ) ^ 2 + 4 * (n : ℤ) := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    have hdiag : ((diag n).map (fun p => (p.1 + p.2 + 1 : ℤ))).sum = ((n : ℤ) + 1) ^ 2 := by
      unfold diag
      rw [List.map_map]
      have hconst : ∀ a ∈ List.range (n + 1), ((a + (n - a) + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by
        intro a ha
        rw [List.mem_range] at ha
        omega
      have hmap :
          List.map ((fun p : ℕ × ℕ => ((p.1 + p.2 + 1 : ℕ) : ℤ)) ∘ fun a => (a, n - a))
            (List.range (n + 1)) =
          List.map (fun _ => ((n : ℤ) + 1)) (List.range (n + 1)) := by
        refine List.map_congr_left fun a ha => ?_
        exact hconst a ha
      have hmap' :
          List.map ((fun p : ℕ × ℕ => (p.1 : ℤ) + (p.2 : ℤ) + 1) ∘ fun a => (a, n - a))
            (List.range (n + 1)) =
          List.map (fun _ => ((n : ℤ) + 1)) (List.range (n + 1)) := by
        refine List.map_congr_left fun a ha => ?_
        rw [List.mem_range] at ha
        dsimp
        omega
      rw [hmap', List.map_const', List.sum_replicate, List.length_range]
      simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    simp only [tri, List.map_append, List.sum_append, hdiag]
    push_cast
    linarith

-- Quadrant embeddings of tri n into V n

private def qPP (n : ℕ) (p : ℕ × ℕ) (hp : p.1 + p.2 < n) : V n :=
  ⟨((p.1 : ℤ), (p.2 : ℤ)), by unfold mag; omega⟩

private def qMM (n : ℕ) (p : ℕ × ℕ) (hp : p.1 + p.2 < n) : V n :=
  ⟨(-(p.1 : ℤ) - 1, -(p.2 : ℤ) - 1), by unfold mag; omega⟩

private def qPM (n : ℕ) (p : ℕ × ℕ) (hp : p.1 + p.2 < n) : V n :=
  ⟨((p.1 : ℤ), -(p.2 : ℤ) - 1), by unfold mag; omega⟩

private def qMP (n : ℕ) (p : ℕ × ℕ) (hp : p.1 + p.2 < n) : V n :=
  ⟨(-(p.1 : ℤ) - 1, (p.2 : ℤ)), by unfold mag; omega⟩

-- Upper bound for any list of vertices

private def sumR {n : ℕ} (l : List (V n)) : ℤ :=
  (l.map (fun u => (r u.val : ℤ))).sum

private lemma lengthFrom_upper {n : ℕ} :
    ∀ (t : List (V n)) (v : V n),
      (lengthFrom (graph n).dist v t : ℤ) + (r v.val : ℤ) + (r (t.getLastD v).val : ℤ) ≤
        2 * (r v.val : ℤ) + 2 * sumR t := by
  intro t
  induction t with
  | nil =>
    intro v
    simp only [lengthFrom, sumR, List.getLastD_nil, List.map_nil, List.sum_nil]
    omega
  | cons w t' ih =>
    intro v
    have hstep : ((graph n).dist v w : ℤ) ≤ (r v.val : ℤ) + (r w.val : ℤ) := by
      rw [dist_eq_taxi]
      exact taxi_le_r_add v.val w.val
    have hih := ih w
    have hlast : (w :: t').getLastD v = t'.getLastD w := List.getLastD_cons
    simp only [lengthFrom, Nat.cast_add, hlast, sumR, List.map_cons, List.sum_cons] at hih ⊢
    linarith

private lemma lengthFrom_upper_cross {n : ℕ} :
    ∀ (t : List (V n)) (v : V n),
      (∃ u ∈ t, inPairA u.val ≠ inPairA v.val) →
      (lengthFrom (graph n).dist v t : ℤ) + (r v.val : ℤ) + (r (t.getLastD v).val : ℤ) + 1 ≤
        2 * (r v.val : ℤ) + 2 * sumR t := by
  intro t
  induction t with
  | nil =>
    intro v h
    rcases h with ⟨u, hu, _⟩
    simp at hu
  | cons w t' ih =>
    intro v h
    have hlast : (w :: t').getLastD v = t'.getLastD w := List.getLastD_cons
    by_cases hvw : inPairA w.val ≠ inPairA v.val
    · have hstep : ((graph n).dist v w : ℤ) + 1 ≤ (r v.val : ℤ) + (r w.val : ℤ) := by
        rw [dist_eq_taxi]
        exact taxi_le_r_add_sub_one (Ne.symm hvw)
      have hih := lengthFrom_upper t' w
      simp only [lengthFrom, Nat.cast_add, hlast, sumR, List.map_cons, List.sum_cons] at hih ⊢
      linarith
    · push_neg at hvw
      have hstep : ((graph n).dist v w : ℤ) ≤ (r v.val : ℤ) + (r w.val : ℤ) := by
        rw [dist_eq_taxi]
        exact taxi_le_r_add v.val w.val
      have hex : ∃ u ∈ t', inPairA u.val ≠ inPairA w.val := by
        rcases h with ⟨u, hu, hne⟩
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu'
        · exact absurd hvw hne
        · exact ⟨u, hu', by rwa [hvw]⟩
      have hih := ih w hex
      simp only [lengthFrom, Nat.cast_add, hlast, sumR, List.map_cons, List.sum_cons] at hih ⊢
      linarith

-- Construction of optimal Hamiltonian path

private def interleave {α : Type*} : List α → List α → List α
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => a :: b :: interleave as bs

private lemma mem_interleave {α : Type*} :
    ∀ (l₁ l₂ : List α), l₁.length = l₂.length →
      ∀ x, x ∈ interleave l₁ l₂ ↔ x ∈ l₁ ∨ x ∈ l₂
  | [], [], _, x => by simp [interleave]
  | a :: as, b :: bs, hlen, x => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [interleave, List.mem_cons, mem_interleave as bs hlen]
    tauto

private lemma nodup_interleave {α : Type*} :
    ∀ (l₁ l₂ : List α), l₁.length = l₂.length →
      l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ → x ∉ l₂) →
      (interleave l₁ l₂).Nodup
  | [], [], _, _, _, _ => by simp [interleave]
  | a :: as, b :: bs, hlen, hnd1, hnd2, hdisj => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [List.nodup_cons] at hnd1 hnd2
    have hdisj' : ∀ x, x ∈ as → x ∉ bs := fun x hx hxb =>
      hdisj x (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem b hxb)
    have hih := nodup_interleave as bs hlen hnd1.2 hnd2.2 hdisj'
    have hab : a ≠ b := fun h => hdisj a (List.mem_cons_self) (h ▸ List.mem_cons_self)
    rw [interleave, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, hih⟩
    · simp only [List.mem_cons, mem_interleave as bs hlen, not_or]
      exact ⟨hab, hnd1.1, fun h => hdisj a List.mem_cons_self (List.mem_cons_of_mem b h)⟩
    · simp only [mem_interleave as bs hlen, not_or]
      exact ⟨fun h => hdisj b (List.mem_cons_of_mem a h) List.mem_cons_self, hnd2.1⟩

private lemma getLastD_interleave {α : Type*} :
    ∀ (l₁ l₂ : List α) (d : α), l₁.length = l₂.length → l₁ ≠ [] →
      (interleave l₁ l₂).getLastD d = l₂.getLastD d
  | [], _, _, _, h => absurd rfl h
  | [_], [b], _, _, _ => rfl
  | _ :: a :: as, _ :: b :: bs, d, hlen, _ => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hih := getLastD_interleave (a :: as) (b :: bs) d (by simp [hlen]) (by simp)
    simpa [interleave] using hih

private lemma lengthFrom_exact {n : ℕ} :
    ∀ (t : List (V n)) (v : V n),
      (List.IsChain (fun a b : V n => ((graph n).dist a b : ℤ) = (r a.val : ℤ) + (r b.val : ℤ)) (v :: t)) →
      (lengthFrom (graph n).dist v t : ℤ) + (r v.val : ℤ) + (r (t.getLastD v).val : ℤ) =
        2 * (r v.val : ℤ) + 2 * sumR t := by
  intro t
  induction t with
  | nil =>
    intro v _
    simp only [lengthFrom, sumR, List.getLastD_nil, List.map_nil, List.sum_nil]
    omega
  | cons w t' ih =>
    intro v hch
    rw [List.isChain_cons_cons] at hch
    have hlast : (w :: t').getLastD v = t'.getLastD w := List.getLastD_cons
    have hih := ih w hch.2
    simp only [lengthFrom, Nat.cast_add, hlast, sumR, List.map_cons, List.sum_cons] at hih ⊢
    linarith [hch.1]

private lemma length_append_eq {α : Type*} (d : α → α → ℕ) :
    ∀ (l₁ : List α) (v₁ : α) (v₂ : α) (t₂ : List α),
      length d ((v₁ :: l₁) ++ (v₂ :: t₂)) =
        length d (v₁ :: l₁) + d (l₁.getLastD v₁) v₂ + length d (v₂ :: t₂) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro v₁ v₂ t₂
    simp [length, lengthFrom]
  | cons w t₁ ih =>
    intro v₁ v₂ t₂
    have hih := ih w v₂ t₂
    simp only [List.cons_append, length, lengthFrom, List.getLastD_cons] at hih ⊢
    omega

private lemma isChain_interleave {α : Type*} (R : α → α → Prop) (P Q : α → Prop)
    (hPQ : ∀ a b, P a → Q b → R a b) (hQP : ∀ b a, Q b → P a → R b a) :
    ∀ (l₁ l₂ : List α), l₁.length = l₂.length →
      (∀ a ∈ l₁, P a) → (∀ b ∈ l₂, Q b) →
      List.IsChain R (interleave l₁ l₂)
  | [], [], _, _, _ => by simp [interleave]
  | [a], [b], _, hP, hQ => by
    simp only [interleave, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact hPQ a b (hP a List.mem_cons_self) (hQ b List.mem_cons_self)
  | a₁ :: a₂ :: as, b₁ :: b₂ :: bs, hlen, hP, hQ => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hih := isChain_interleave R P Q hPQ hQP (a₂ :: as) (b₂ :: bs) (by simp [hlen])
      (fun x hx => hP x (List.mem_cons_of_mem a₁ hx))
      (fun x hx => hQ x (List.mem_cons_of_mem b₁ hx))
    simp only [interleave] at hih ⊢
    rw [List.isChain_cons_cons, List.isChain_cons_cons]
    exact ⟨hPQ a₁ b₁ (hP a₁ List.mem_cons_self) (hQ b₁ List.mem_cons_self),
           hQP b₁ a₂ (hQ b₁ List.mem_cons_self) (hP a₂ (List.mem_cons_of_mem a₁ List.mem_cons_self)),
           hih⟩

private lemma exists_optimal_order (n : ℕ) (hn : 1 ≤ n) :
    ∃ l : List (V n), Order l ∧
      3 * (2 * sumR l) = 8 * (n : ℤ) ^ 3 + 12 * (n : ℤ) ^ 2 + 4 * (n : ℤ) ∧
      (length (graph n).dist l : ℤ) + 3 = 2 * sumR l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨rest, htri⟩ := tri_succ_head m
  have hmem_rest : ∀ p ∈ rest, p.1 + p.2 < m + 1 := by
    intro p hp
    have : p ∈ tri (m + 1) := by rw [htri]; exact List.mem_cons_of_mem _ hp
    exact mem_tri.mp this
  have h00 : (0 : ℕ) + 0 < m + 1 := by omega
  let p00 : V (m + 1) := qPP (m + 1) (0, 0) h00
  let m00 : V (m + 1) := qMM (m + 1) (0, 0) h00
  let pm00 : V (m + 1) := qPM (m + 1) (0, 0) h00
  let mp00 : V (m + 1) := qMP (m + 1) (0, 0) h00
  let restAtt : List {p : ℕ × ℕ // p ∈ rest} := rest.attach
  let lPP : List (V (m + 1)) := p00 :: restAtt.map (fun x => qPP (m + 1) x.1 (hmem_rest x.1 x.2))
  let lMM : List (V (m + 1)) := restAtt.map (fun x => qMM (m + 1) x.1 (hmem_rest x.1 x.2)) ++ [m00]
  let lPM : List (V (m + 1)) := pm00 :: restAtt.map (fun x => qPM (m + 1) x.1 (hmem_rest x.1 x.2))
  let lMP : List (V (m + 1)) := restAtt.map (fun x => qMP (m + 1) x.1 (hmem_rest x.1 x.2)) ++ [mp00]
  let listA := interleave lPP lMM
  let listB := interleave lPM lMP
  let full := listA ++ listB
  have hnd_tri : ((0, 0) :: rest).Nodup := htri ▸ nodup_tri (m + 1)
  rw [List.nodup_cons] at hnd_tri
  have h00_not_rest : (0, 0) ∉ rest := hnd_tri.1
  have hnd_rest : rest.Nodup := hnd_tri.2
  have hnd_att : restAtt.Nodup := List.nodup_attach.mpr hnd_rest
  have hlenA : lPP.length = lMM.length := by simp [lPP, lMM]
  have hlenB : lPM.length = lMP.length := by simp [lPM, lMP]
  -- Quadrant predicates
  let isPP (v : V (m + 1)) : Prop := 0 ≤ v.val.1 ∧ 0 ≤ v.val.2
  let isMM (v : V (m + 1)) : Prop := v.val.1 < 0 ∧ v.val.2 < 0
  let isPM (v : V (m + 1)) : Prop := 0 ≤ v.val.1 ∧ v.val.2 < 0
  let isMP (v : V (m + 1)) : Prop := v.val.1 < 0 ∧ 0 ≤ v.val.2
  have h_lPP_q : ∀ v ∈ lPP, isPP v := by
    intro v hv
    simp only [lPP, List.mem_cons, List.mem_map] at hv
    rcases hv with rfl | ⟨x, _, rfl⟩
    · exact ⟨by simp [p00, qPP], by simp [p00, qPP]⟩
    · exact ⟨by simp [qPP], by simp [qPP]⟩
  have h_lMM_q : ∀ v ∈ lMM, isMM v := by
    intro v hv
    simp only [lMM, List.mem_append, List.mem_map, List.mem_singleton] at hv
    rcases hv with ⟨x, _, rfl⟩ | rfl
    · exact ⟨by simp [qMM]; omega, by simp [qMM]; omega⟩
    · exact ⟨by simp [m00, qMM], by simp [m00, qMM]⟩
  have h_lPM_q : ∀ v ∈ lPM, isPM v := by
    intro v hv
    simp only [lPM, List.mem_cons, List.mem_map] at hv
    rcases hv with rfl | ⟨x, _, rfl⟩
    · exact ⟨by simp [pm00, qPM], by simp [pm00, qPM]⟩
    · exact ⟨by simp [qPM], by simp [qPM]; omega⟩
  have h_lMP_q : ∀ v ∈ lMP, isMP v := by
    intro v hv
    simp only [lMP, List.mem_append, List.mem_map, List.mem_singleton] at hv
    rcases hv with ⟨x, _, rfl⟩ | rfl
    · exact ⟨by simp [qMP]; omega, by simp [qMP]⟩
    · exact ⟨by simp [mp00, qMP], by simp [mp00, qMP]⟩
  -- Nodup of the 4 lists
  have hnd_PP : lPP.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, List.Nodup.map ?_ hnd_att⟩
    · simp only [List.mem_map, not_exists, not_and]
      intro x _ heq
      have h1 : x.1.1 = 0 ∧ x.1.2 = 0 := by
        have hv := congrArg Subtype.val heq
        simp only [p00, qPP, Prod.mk.injEq] at hv
        omega
      have hx00 : x.1 = (0, 0) := Prod.ext h1.1 h1.2
      exact h00_not_rest (hx00 ▸ x.2)
    · intro x y h
      have hv := congrArg Subtype.val h
      simp only [qPP, Prod.mk.injEq] at hv
      exact Subtype.ext (Prod.ext (by omega) (by omega))
  have hnd_MM : lMM.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.Nodup.map ?_ hnd_att, List.nodup_singleton _, ?_⟩
    · intro x y h
      have hv := congrArg Subtype.val h
      simp only [qMM, Prod.mk.injEq] at hv
      exact Subtype.ext (Prod.ext (by omega) (by omega))
    · intro a ha b hb hab
      rw [List.mem_singleton] at hb
      subst hb; subst hab
      simp only [List.mem_map] at ha
      rcases ha with ⟨x, _, heq⟩
      have hv := congrArg Subtype.val heq
      simp only [m00, qMM, Prod.mk.injEq] at hv
      have hx00 : x.1 = (0, 0) := Prod.ext (by omega) (by omega)
      exact h00_not_rest (hx00 ▸ x.2)
  have hnd_PM : lPM.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, List.Nodup.map ?_ hnd_att⟩
    · simp only [List.mem_map, not_exists, not_and]
      intro x _ heq
      have hv := congrArg Subtype.val heq
      simp only [pm00, qPM, Prod.mk.injEq] at hv
      have hx00 : x.1 = (0, 0) := Prod.ext (by omega) (by omega)
      exact h00_not_rest (hx00 ▸ x.2)
    · intro x y h
      have hv := congrArg Subtype.val h
      simp only [qPM, Prod.mk.injEq] at hv
      exact Subtype.ext (Prod.ext (by omega) (by omega))
  have hnd_MP : lMP.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.Nodup.map ?_ hnd_att, List.nodup_singleton _, ?_⟩
    · intro x y h
      have hv := congrArg Subtype.val h
      simp only [qMP, Prod.mk.injEq] at hv
      exact Subtype.ext (Prod.ext (by omega) (by omega))
    · intro a ha b hb hab
      rw [List.mem_singleton] at hb
      subst hb; subst hab
      simp only [List.mem_map] at ha
      rcases ha with ⟨x, _, heq⟩
      have hv := congrArg Subtype.val heq
      simp only [mp00, qMP, Prod.mk.injEq] at hv
      have hx00 : x.1 = (0, 0) := Prod.ext (by omega) (by omega)
      exact h00_not_rest (hx00 ▸ x.2)
  have hnd_A : listA.Nodup :=
    nodup_interleave lPP lMM hlenA hnd_PP hnd_MM (fun v hv1 hv2 => by
      have h1 := h_lPP_q v hv1
      have h2 := h_lMM_q v hv2
      omega)
  have hnd_B : listB.Nodup :=
    nodup_interleave lPM lMP hlenB hnd_PM hnd_MP (fun v hv1 hv2 => by
      have h1 := h_lPM_q v hv1
      have h2 := h_lMP_q v hv2
      omega)
  have hnd_full : full.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd_A, hnd_B, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [mem_interleave lPP lMM hlenA] at ha
    rw [mem_interleave lPM lMP hlenB] at hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · have := h_lPP_q a ha; have := h_lPM_q a hb; omega
    · have := h_lPP_q a ha; have := h_lMP_q a hb; omega
    · have := h_lMM_q a ha; have := h_lPM_q a hb; omega
    · have := h_lMM_q a ha; have := h_lMP_q a hb; omega
  -- Every vertex of V (m + 1) belongs to full
  have hmem_full : ∀ v : V (m + 1), v ∈ full := by
    intro v
    rcases v with ⟨⟨vx, vy⟩, hv⟩
    have hmem_tri : (mag vx |>.toNat, mag vy |>.toNat) ∈ tri (m + 1) := by
      rw [mem_tri]
      have h1 := mag_nonneg vx
      have h2 := mag_nonneg vy
      dsimp at hv ⊢; omega
    rw [htri, List.mem_cons] at hmem_tri
    by_cases hx : 0 ≤ vx <;> by_cases hy : 0 ≤ vy
    · refine List.mem_append_left listB ((mem_interleave lPP lMM hlenA _).mpr (Or.inl ?_))
      rcases hmem_tri with h0 | hrest
      · refine List.mem_cons.mpr (Or.inl ?_)
        apply Subtype.ext; simp only [p00, qPP, Prod.mk.injEq]
        have := mag_eq_of_nonneg hx; have := mag_eq_of_nonneg hy
        have h0x := congrArg Prod.fst h0; have h0y := congrArg Prod.snd h0
        dsimp at h0x h0y; omega
      · refine List.mem_cons.mpr (Or.inr ?_)
        refine List.mem_map.mpr ⟨⟨((mag vx).toNat, (mag vy).toNat), hrest⟩, List.mem_attach _ _, ?_⟩
        apply Subtype.ext; simp only [qPP, Prod.mk.injEq]
        have := mag_eq_of_nonneg hx; have := mag_eq_of_nonneg hy; omega
    · refine List.mem_append_right listA ((mem_interleave lPM lMP hlenB _).mpr (Or.inl ?_))
      rcases hmem_tri with h0 | hrest
      · refine List.mem_cons.mpr (Or.inl ?_)
        apply Subtype.ext; simp only [pm00, qPM, Prod.mk.injEq]
        have := mag_eq_of_nonneg hx; have := mag_eq_of_neg (by omega : vy < 0)
        have h0x := congrArg Prod.fst h0; have h0y := congrArg Prod.snd h0
        dsimp at h0x h0y; omega
      · refine List.mem_cons.mpr (Or.inr ?_)
        refine List.mem_map.mpr ⟨⟨((mag vx).toNat, (mag vy).toNat), hrest⟩, List.mem_attach _ _, ?_⟩
        apply Subtype.ext; simp only [qPM, Prod.mk.injEq]
        have := mag_eq_of_nonneg hx; have := mag_eq_of_neg (by omega : vy < 0); omega
    · refine List.mem_append_right listA ((mem_interleave lPM lMP hlenB _).mpr (Or.inr ?_))
      rcases hmem_tri with h0 | hrest
      · refine List.mem_append_right _ (List.mem_singleton.mpr ?_)
        apply Subtype.ext; simp only [mp00, qMP, Prod.mk.injEq]
        have := mag_eq_of_neg (by omega : vx < 0); have := mag_eq_of_nonneg hy
        have h0x := congrArg Prod.fst h0; have h0y := congrArg Prod.snd h0
        dsimp at h0x h0y; omega
      · refine List.mem_append_left _ (List.mem_map.mpr ⟨⟨((mag vx).toNat, (mag vy).toNat), hrest⟩, List.mem_attach _ _, ?_⟩)
        apply Subtype.ext; simp only [qMP, Prod.mk.injEq]
        have := mag_eq_of_neg (by omega : vx < 0); have := mag_eq_of_nonneg hy; omega
    · refine List.mem_append_left listB ((mem_interleave lPP lMM hlenA _).mpr (Or.inr ?_))
      rcases hmem_tri with h0 | hrest
      · refine List.mem_append_right _ (List.mem_singleton.mpr ?_)
        apply Subtype.ext; simp only [m00, qMM, Prod.mk.injEq]
        have := mag_eq_of_neg (by omega : vx < 0); have := mag_eq_of_neg (by omega : vy < 0)
        have h0x := congrArg Prod.fst h0; have h0y := congrArg Prod.snd h0
        dsimp at h0x h0y; omega
      · refine List.mem_append_left _ (List.mem_map.mpr ⟨⟨((mag vx).toNat, (mag vy).toNat), hrest⟩, List.mem_attach _ _, ?_⟩)
        apply Subtype.ext; simp only [qMM, Prod.mk.injEq]
        have := mag_eq_of_neg (by omega : vx < 0); have := mag_eq_of_neg (by omega : vy < 0); omega
  -- Exact sumR of full
  have hsum_interleave : ∀ (l₁ l₂ : List (V (m + 1))), l₁.length = l₂.length →
      sumR (interleave l₁ l₂) = sumR l₁ + sumR l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ hlen
      cases l₂ with
      | nil => simp [interleave, sumR]
      | cons _ _ => simp at hlen
    | cons a as ih =>
      intro l₂ hlen
      cases l₂ with
      | nil => simp at hlen
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        have h := ih bs hlen
        simp only [interleave, sumR, List.map_cons, List.sum_cons] at h ⊢
        linarith
  have hsum_tri_part :
      ∀ (f : (p : ℕ × ℕ) → p.1 + p.2 < m + 1 → V (m + 1)),
        (∀ p hp, (r (f p hp).val : ℤ) = (p.1 : ℤ) + (p.2 : ℤ) + 1) →
        (restAtt.map (fun x => (r (f x.1 (hmem_rest x.1 x.2)).val : ℤ))).sum + 1 =
          ((tri (m + 1)).map (fun p => (p.1 : ℤ) + (p.2 : ℤ) + 1)).sum := by
    intro f hf
    rw [htri, List.map_cons, List.sum_cons]
    have hmap :
        restAtt.map (fun x => (r (f x.1 (hmem_rest x.1 x.2)).val : ℤ)) =
        rest.map (fun p => (p.1 : ℤ) + (p.2 : ℤ) + 1) := by
      have h1 : restAtt.map (fun x => (r (f x.1 (hmem_rest x.1 x.2)).val : ℤ)) =
          restAtt.map (fun x => (x.1.1 : ℤ) + (x.1.2 : ℤ) + 1) := by
        refine List.map_congr_left fun x _ => hf x.1 (hmem_rest x.1 x.2)
      rw [h1]
      exact List.attach_map_val (f := fun p : ℕ × ℕ => (p.1 : ℤ) + (p.2 : ℤ) + 1)
    rw [hmap]
    simp only [Nat.cast_zero, zero_add]
    ring
  have hr_qPP : ∀ p hp, (r (qPP (m + 1) p hp).val : ℤ) = (p.1 : ℤ) + (p.2 : ℤ) + 1 := by
    intro p hp; rw [r_coe]; simp [qPP, mag]; omega
  have hr_qMM : ∀ p hp, (r (qMM (m + 1) p hp).val : ℤ) = (p.1 : ℤ) + (p.2 : ℤ) + 1 := by
    intro p hp; rw [r_coe]; simp [qMM, mag]; omega
  have hr_qPM : ∀ p hp, (r (qPM (m + 1) p hp).val : ℤ) = (p.1 : ℤ) + (p.2 : ℤ) + 1 := by
    intro p hp; rw [r_coe]; simp [qPM, mag]; omega
  have hr_qMP : ∀ p hp, (r (qMP (m + 1) p hp).val : ℤ) = (p.1 : ℤ) + (p.2 : ℤ) + 1 := by
    intro p hp; rw [r_coe]; simp [qMP, mag]; omega
  have hsum_lPP : sumR lPP = ((tri (m + 1)).map (fun p => (p.1 : ℤ) + (p.2 : ℤ) + 1)).sum := by
    have h := hsum_tri_part (qPP (m + 1)) hr_qPP
    simp only [sumR, lPP, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    have hp0 : (r p00.val : ℤ) = 1 := by simpa [p00] using hr_qPP (0, 0) h00
    linarith
  have hsum_lMM : sumR lMM = ((tri (m + 1)).map (fun p => (p.1 : ℤ) + (p.2 : ℤ) + 1)).sum := by
    have h := hsum_tri_part (qMM (m + 1)) hr_qMM
    simp only [sumR, lMM, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.map_map, Function.comp_def]
    have hm0 : (r m00.val : ℤ) = 1 := by simpa [m00] using hr_qMM (0, 0) h00
    linarith
  have hsum_lPM : sumR lPM = ((tri (m + 1)).map (fun p => (p.1 : ℤ) + (p.2 : ℤ) + 1)).sum := by
    have h := hsum_tri_part (qPM (m + 1)) hr_qPM
    simp only [sumR, lPM, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    have hpm0 : (r pm00.val : ℤ) = 1 := by simpa [pm00] using hr_qPM (0, 0) h00
    linarith
  have hsum_lMP : sumR lMP = ((tri (m + 1)).map (fun p => (p.1 : ℤ) + (p.2 : ℤ) + 1)).sum := by
    have h := hsum_tri_part (qMP (m + 1)) hr_qMP
    simp only [sumR, lMP, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.map_map, Function.comp_def]
    have hmp0 : (r mp00.val : ℤ) = 1 := by simpa [mp00] using hr_qMP (0, 0) h00
    linarith
  have hsum_full : sumR full = 4 * ((tri (m + 1)).map (fun p => (p.1 : ℤ) + (p.2 : ℤ) + 1)).sum := by
    have hA : sumR listA = sumR lPP + sumR lMM := hsum_interleave lPP lMM hlenA
    have hB : sumR listB = sumR lPM + sumR lMP := hsum_interleave lPM lMP hlenB
    have hAB : sumR full = sumR listA + sumR listB := by
      simp [full, sumR]
    linarith
  have hpoly : 3 * (2 * sumR full) =
      8 * ((m + 1 : ℕ) : ℤ) ^ 3 + 12 * ((m + 1 : ℕ) : ℤ) ^ 2 + 4 * ((m + 1 : ℕ) : ℤ) := by
    have hst := sum_tri_r (m + 1)
    rw [hsum_full]
    linarith
  -- Exact path length of full
  have hchA : List.IsChain (fun a b : V (m + 1) =>
      ((graph (m + 1)).dist a b : ℤ) = (r a.val : ℤ) + (r b.val : ℤ)) listA := by
    refine isChain_interleave _ isPP isMM ?_ ?_ lPP lMM hlenA h_lPP_q h_lMM_q
    · intro a b ha hb
      rw [dist_eq_taxi, r_coe, r_coe, taxi,
          abs_sub_eq_mag_opp_sign a.val.1 b.val.1 (Or.inl ⟨ha.1, hb.1⟩),
          abs_sub_eq_mag_opp_sign a.val.2 b.val.2 (Or.inl ⟨ha.2, hb.2⟩)]
      ring
    · intro b a hb ha
      rw [dist_eq_taxi, r_coe, r_coe, taxi,
          abs_sub_eq_mag_opp_sign b.val.1 a.val.1 (Or.inr ⟨hb.1, ha.1⟩),
          abs_sub_eq_mag_opp_sign b.val.2 a.val.2 (Or.inr ⟨hb.2, ha.2⟩)]
      ring
  have hchB : List.IsChain (fun a b : V (m + 1) =>
      ((graph (m + 1)).dist a b : ℤ) = (r a.val : ℤ) + (r b.val : ℤ)) listB := by
    refine isChain_interleave _ isPM isMP ?_ ?_ lPM lMP hlenB h_lPM_q h_lMP_q
    · intro a b ha hb
      rw [dist_eq_taxi, r_coe, r_coe, taxi,
          abs_sub_eq_mag_opp_sign a.val.1 b.val.1 (Or.inl ⟨ha.1, hb.1⟩),
          abs_sub_eq_mag_opp_sign a.val.2 b.val.2 (Or.inr ⟨ha.2, hb.2⟩)]
      ring
    · intro b a hb ha
      rw [dist_eq_taxi, r_coe, r_coe, taxi,
          abs_sub_eq_mag_opp_sign b.val.1 a.val.1 (Or.inr ⟨hb.1, ha.1⟩),
          abs_sub_eq_mag_opp_sign b.val.2 a.val.2 (Or.inl ⟨hb.2, ha.2⟩)]
      ring
  -- Express listA = p00 :: tailA and listB = pm00 :: tailB
  have hA_cons : ∃ tailA, listA = p00 :: tailA ∧ tailA.getLastD p00 = m00 := by
    have hMM_ne : lMM ≠ [] := by simp [lMM]
    cases hMM : lMM with
    | nil => exact absurd hMM hMM_ne
    | cons b bs =>
      refine ⟨b :: interleave (restAtt.map (fun x => qPP (m + 1) x.1 (hmem_rest x.1 x.2))) bs, ?_, ?_⟩
      · simp [listA, lPP, hMM, interleave]
      · have hlast := getLastD_interleave lPP lMM p00 hlenA (by simp [lPP])
        have hlastMM : lMM.getLastD p00 = m00 := by simp [lMM]
        have hlast' : (interleave lPP lMM).getLastD p00 = m00 := by rw [hlast, hlastMM]
        have hlastA : (p00 :: b :: interleave (restAtt.map (fun x => qPP (m + 1) x.1 (hmem_rest x.1 x.2))) bs).getLastD p00 =
            (b :: interleave (restAtt.map (fun x => qPP (m + 1) x.1 (hmem_rest x.1 x.2))) bs).getLastD p00 := rfl
        rw [← hlastA]
        simpa [lPP, hMM, interleave] using hlast'
  have hB_cons : ∃ tailB, listB = pm00 :: tailB ∧ tailB.getLastD pm00 = mp00 := by
    have hMP_ne : lMP ≠ [] := by simp [lMP]
    cases hMP : lMP with
    | nil => exact absurd hMP hMP_ne
    | cons b bs =>
      refine ⟨b :: interleave (restAtt.map (fun x => qPM (m + 1) x.1 (hmem_rest x.1 x.2))) bs, ?_, ?_⟩
      · simp [listB, lPM, hMP, interleave]
      · have hlast := getLastD_interleave lPM lMP pm00 hlenB (by simp [lPM])
        have hlastMP : lMP.getLastD pm00 = mp00 := by simp [lMP]
        have hlast' : (interleave lPM lMP).getLastD pm00 = mp00 := by rw [hlast, hlastMP]
        have hlastB : (pm00 :: b :: interleave (restAtt.map (fun x => qPM (m + 1) x.1 (hmem_rest x.1 x.2))) bs).getLastD pm00 =
            (b :: interleave (restAtt.map (fun x => qPM (m + 1) x.1 (hmem_rest x.1 x.2))) bs).getLastD pm00 := rfl
        rw [← hlastB]
        simpa [lPM, hMP, interleave] using hlast'
  obtain ⟨tailA, hAeq, hAlast⟩ := hA_cons
  obtain ⟨tailB, hBeq, hBlast⟩ := hB_cons
  have hlen_A : (length (graph (m + 1)).dist listA : ℤ) + 2 = 2 * sumR listA := by
    rw [hAeq] at hchA ⊢
    have h := lengthFrom_exact tailA p00 hchA
    rw [hAlast] at h
    have hp0 : (r p00.val : ℤ) = 1 := by simpa [p00] using hr_qPP (0, 0) h00
    have hm0 : (r m00.val : ℤ) = 1 := by simpa [m00] using hr_qMM (0, 0) h00
    simp only [length, sumR, List.map_cons, List.sum_cons] at h ⊢
    linarith
  have hlen_B : (length (graph (m + 1)).dist listB : ℤ) + 2 = 2 * sumR listB := by
    rw [hBeq] at hchB ⊢
    have h := lengthFrom_exact tailB pm00 hchB
    rw [hBlast] at h
    have hpm0 : (r pm00.val : ℤ) = 1 := by simpa [pm00] using hr_qPM (0, 0) h00
    have hmp0 : (r mp00.val : ℤ) = 1 := by simpa [mp00] using hr_qMP (0, 0) h00
    simp only [length, sumR, List.map_cons, List.sum_cons] at h ⊢
    linarith
  have hcross : ((graph (m + 1)).dist m00 pm00 : ℤ) = 1 := by
    rw [dist_eq_taxi]
    simp [m00, pm00, qMM, qPM, taxi]
  have hlen_full : (length (graph (m + 1)).dist full : ℤ) + 3 = 2 * sumR full := by
    have happ : length (graph (m + 1)).dist full =
        length (graph (m + 1)).dist listA + (graph (m + 1)).dist m00 pm00 +
          length (graph (m + 1)).dist listB := by
      show length (graph (m + 1)).dist (listA ++ listB) = _
      rw [hAeq, hBeq, length_append_eq, hAlast]
    have hAB : sumR full = sumR listA + sumR listB := by simp [full, sumR]
    omega
  exact ⟨full, ⟨hnd_full, hmem_full⟩, hpoly, hlen_full⟩

private lemma perm_sum_map_eq_int {α : Type*} (f : α → ℤ) {a b : List α} (h : a.Perm b) :
    (a.map f).sum = (b.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp; ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma sumR_eq_of_order {n : ℕ} {l₁ l₂ : List (V n)} (h₁ : Order l₁) (h₂ : Order l₂) :
    sumR l₁ = sumR l₂ := by
  have hperm : l₁.Perm l₂ := (List.perm_ext_iff_of_nodup h₁.1 h₂.1).mpr fun v =>
    ⟨fun _ => h₂.2 v, fun _ => h₁.2 v⟩
  exact perm_sum_map_eq_int (fun u : V n => (r u.val : ℤ)) hperm

theorem result : Statement := by
  refine ⟨dist_eq_taxi, ?_⟩
  intro n hn
  obtain ⟨l₀, hord₀, hpoly₀, hlen₀⟩ := exists_optimal_order n hn
  have hnat : 3 * (2 * sumR l₀) = ((8 * n ^ 3 + 12 * n ^ 2 + 4 * n : ℕ) : ℤ) := by
    push_cast
    exact hpoly₀
  have hq : (((8 * n ^ 3 + 12 * n ^ 2 + 4 * n) / 3 : ℕ) : ℤ) = 2 * sumR l₀ := by
    omega
  have htarget : ((8 * n ^ 3 + 12 * n ^ 2 + 4 * n) / 3 - 3 : ℕ) = length (graph n).dist l₀ := by
    omega
  constructor
  · exact ⟨l₀, hord₀, htarget.symm⟩
  · intro m hm
    rcases hm with ⟨l, hord, rfl⟩
    have hsum_eq : sumR l = sumR l₀ := sumR_eq_of_order hord hord₀
    cases hl : l with
    | nil =>
      have h00 : (⟨(0, 0), by unfold mag; omega⟩ : V n) ∈ l := hord.2 _
      rw [hl] at h00
      simp at h00
    | cons v t =>
      have hex : ∃ u ∈ t, inPairA u.val ≠ inPairA v.val := by
        let a0 : V n := ⟨(0, 0), by unfold mag; omega⟩
        let b0 : V n := ⟨(0, -1), by unfold mag; omega⟩
        have ha : a0 ∈ v :: t := hl ▸ hord.2 a0
        have hb : b0 ∈ v :: t := hl ▸ hord.2 b0
        have hpa : inPairA a0.val = true := rfl
        have hpb : inPairA b0.val = false := rfl
        by_cases hv : inPairA v.val = true
        · simp only [List.mem_cons] at hb
          rcases hb with hbv | hbt
          · rw [← hbv, hpb] at hv; exact absurd hv (by decide)
          · exact ⟨b0, hbt, by rw [hpb, hv]; decide⟩
        · simp only [List.mem_cons] at ha
          rcases ha with hav | hat
          · rw [← hav, hpa] at hv; exact absurd rfl hv
          · exact ⟨a0, hat, by rw [hpa]; exact Ne.symm hv⟩
      have hub := lengthFrom_upper_cross t v hex
      have hrv : 1 ≤ (r v.val : ℤ) := by exact_mod_cast r_pos v.val
      have hrl : 1 ≤ (r (t.getLastD v).val : ℤ) := by exact_mod_cast r_pos (t.getLastD v).val
      have hsum_cons : sumR (v :: t) = (r v.val : ℤ) + sumR t := by
        simp [sumR]
      have hlen_le : (length (graph n).dist (v :: t) : ℤ) + 3 ≤ 2 * sumR l₀ := by
        rw [← hsum_eq, hl, hsum_cons]
        simp only [length]
        linarith
      omega

end OMA.A358035Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a358035.main :=
  OMA.A358035Proof.result
