import OMAStatements.S_mo_178545
import Mathlib

open scoped Classical

namespace E14C
open OMA.S_mo_178545 Finset

section generic
variable {V : Type} [Fintype V] [DecidableEq V]

lemma deg_eq_sum (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    (G.degree v : ℤ) = ∑ u, (if G.Adj v u then (1:ℤ) else 0) := by
  rw [Finset.sum_boole, ← SimpleGraph.card_neighborSet_eq_degree, ← Set.toFinset_card]
  congr 2
  ext w; simp

lemma deg_eq_sum' (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    (G.degree v : ℤ) = ∑ u, (if G.Adj u v then (1:ℤ) else 0) := by
  rw [deg_eq_sum]
  exact Finset.sum_congr rfl (fun u _ => by rw [G.adj_comm])

lemma fire_sum (G : SimpleGraph V) (x : V → ℤ) (v : V) : ∑ u, fire G x v u = ∑ u, x u := by
  unfold fire
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ v,
    if_pos (Finset.mem_univ _), deg_eq_sum]
  ring

lemma fire_nonneg (G : SimpleGraph V) (x : V → ℤ) (v : V) (hx : ∀ i, 0 ≤ x i)
    (legal : (G.degree v : ℤ) ≤ x v) : ∀ i, 0 ≤ fire G x v i := by
  intro i; unfold fire
  by_cases h : i = v
  · subst h
    have : ¬ G.Adj i i := G.irrefl
    rw [if_pos rfl, if_neg this]; linarith
  · simp only [if_neg h]; split_ifs <;> linarith [hx i]

lemma plays_nonneg {G : SimpleGraph V} {x y : V → ℤ} {l : ℕ} (h : Plays G x l y) :
    (∀ i, 0 ≤ x i) → ∀ i, 0 ≤ y i := by
  induction h with
  | nil x => exact id
  | cons v legal tail ih => exact fun hx => ih (fire_nonneg G _ v hx legal)

lemma plays_sum {G : SimpleGraph V} {x y : V → ℤ} {l : ℕ} (h : Plays G x l y) :
    ∑ i, y i = ∑ i, x i := by
  induction h with
  | nil x => rfl
  | cons v legal tail ih => rw [ih, fire_sum]

lemma plays_append {G : SimpleGraph V} {x y : V → ℤ} {l : ℕ} (h : Plays G x l y) :
    ∀ {l' : ℕ} {z : V → ℤ}, Plays G y l' z → Plays G x (l + l') z := by
  induction h with
  | nil x => intro l' z h'; simpa using h'
  | cons v legal tail ih =>
    intro l' z h'
    rw [Nat.add_right_comm]
    exact Plays.cons v legal (ih h')

lemma fire_add (G : SimpleGraph V) (x z : V → ℤ) (v : V) :
    fire G (x + z) v = fire G x v + z := by
  funext u; simp only [fire, Pi.add_apply]; ring

lemma plays_add {G : SimpleGraph V} {x y : V → ℤ} {l : ℕ} (h : Plays G x l y) (z : V → ℤ)
    (hz : ∀ i, 0 ≤ z i) : Plays G (x + z) l (y + z) := by
  induction h with
  | nil x => exact Plays.nil _
  | cons v legal tail ih =>
    refine Plays.cons v ?_ ?_
    · simp only [Pi.add_apply]; linarith [hz v]
    · rw [fire_add]; exact ih

lemma plays_one {G : SimpleGraph V} {x : V → ℤ} (v : V) (legal : (G.degree v : ℤ) ≤ x v) :
    Plays G x 1 (fire G x v) := Plays.cons v legal (Plays.nil _)

lemma plays_count {G : SimpleGraph V} {x y : V → ℤ} {l : ℕ} (h : Plays G x l y) :
    ∃ u : V → ℕ, ∑ v, u v = l ∧
      (∀ w, y w = x w + ∑ v, (if G.Adj v w then ((u v : ℤ) - u w) else 0)) ∧
      (∀ S : Finset V, (∀ v ∈ S, 0 < u v) →
        ∑ w ∈ S, ∑ v ∈ S, (if G.Adj v w then (1:ℤ) else 0) ≤ 2 * ∑ w ∈ S, y w) := by
  induction h with
  | nil x =>
    refine ⟨fun _ => 0, by simp, fun w => by simp, fun S hS => ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp
    · exact absurd (hS v hv) (lt_irrefl 0)
  | @cons x y l v legal tail ih =>
    obtain ⟨u', hsum, hrel, hS⟩ := ih
    refine ⟨fun w => u' w + if w = v then 1 else 0, ?_, ?_, ?_⟩
    · rw [Finset.sum_add_distrib, hsum, Finset.sum_ite_eq' Finset.univ v, if_pos (Finset.mem_univ _)]
    · intro w
      rw [hrel w]
      have hsplit : ∀ v' : V, (if G.Adj v' w then (((u' v' + if v' = v then 1 else 0 : ℕ) : ℤ) -
          ((u' w + if w = v then 1 else 0 : ℕ) : ℤ)) else 0) =
          (if G.Adj v' w then ((u' v' : ℤ) - u' w) else 0) +
          ((if v' = v then (if G.Adj v w then (1:ℤ) else 0) else 0) -
            (if w = v then (1:ℤ) else 0) * (if G.Adj v' w then (1:ℤ) else 0)) := by
        intro v'
        by_cases ha : G.Adj v' w
        · by_cases h1 : v' = v
          · subst h1
            have : w ≠ v' := fun h => G.irrefl (h ▸ ha)
            simp [ha, this] <;> ring
          · by_cases h2 : w = v
            · subst h2; simp [ha, h1] <;> ring
            · simp [ha, h1, h2]
        · by_cases h1 : v' = v
          · subst h1; simp [ha]
          · simp [ha, h1]
      rw [Finset.sum_congr rfl (fun v' _ => hsplit v'), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_ite_eq' Finset.univ v, if_pos (Finset.mem_univ _), ← Finset.mul_sum,
        ← deg_eq_sum' G w]
      unfold fire
      by_cases hw : w = v
      · subst hw
        have : ¬ G.Adj w w := G.irrefl
        simp only [eq_self_iff_true, if_true, if_neg this, mul_one]; ring
      · simp only [if_neg hw]; ring
    · intro S hSpos
      by_cases hall : ∀ w ∈ S, 0 < u' w
      · exact hS S hall
      · push Not at hall
        obtain ⟨w0, hw0S, hw0⟩ := hall
        have hw0v : w0 = v := by
          by_contra hne
          have := hSpos w0 hw0S
          simp only [if_neg hne, add_zero] at this
          omega
        subst hw0v
        have hu0 : u' w0 = 0 := by omega
        set S' := S.erase w0 with hS'
        have hnot : w0 ∉ S' := Finset.notMem_erase w0 S
        have hSeq : S = insert w0 S' := (Finset.insert_erase hw0S).symm
        have hS'pos : ∀ w ∈ S', 0 < u' w := by
          intro w hw
          have hne : w ≠ w0 := Finset.ne_of_mem_erase hw
          have := hSpos w (Finset.mem_of_mem_erase hw)
          simpa [hne] using this
        have IH := hS S' hS'pos
        -- y at w0
        have hy0 : ∑ v' ∈ S', (if G.Adj v' w0 then (1:ℤ) else 0) ≤ y w0 := by
          rw [hrel w0]
          have hf : 0 ≤ fire G x w0 w0 := by
            unfold fire
            have : ¬ G.Adj w0 w0 := G.irrefl
            rw [if_pos rfl, if_neg this]; linarith
          have h1 : ∑ v' ∈ S', (if G.Adj v' w0 then (1:ℤ) else 0) ≤
              ∑ v' ∈ S', (if G.Adj v' w0 then ((u' v' : ℤ) - u' w0) else 0) := by
            apply Finset.sum_le_sum
            intro v' hv'
            have := hS'pos v' hv'
            split_ifs
            · rw [hu0]; push_cast; omega
            · exact le_refl _
          have h2 : ∑ v' ∈ S', (if G.Adj v' w0 then ((u' v' : ℤ) - u' w0) else 0) ≤
              ∑ v', (if G.Adj v' w0 then ((u' v' : ℤ) - u' w0) else 0) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            intro v' _ _
            split_ifs
            · rw [hu0]; push_cast; omega
            · exact le_refl _
          linarith
        rw [hSeq, Finset.sum_insert hnot, Finset.sum_insert hnot, Finset.sum_insert hnot]
        have hinner : ∀ w ∈ S', ∑ v' ∈ insert w0 S', (if G.Adj v' w then (1:ℤ) else 0) =
            (if G.Adj w0 w then (1:ℤ) else 0) + ∑ v' ∈ S', (if G.Adj v' w then (1:ℤ) else 0) := by
          intro w _; rw [Finset.sum_insert hnot]
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
        have hself : ¬ G.Adj w0 w0 := G.irrefl
        simp only [if_neg hself, zero_add]
        have hsym : ∑ w ∈ S', (if G.Adj w0 w then (1:ℤ) else 0) =
            ∑ v' ∈ S', (if G.Adj v' w0 then (1:ℤ) else 0) :=
          Finset.sum_congr rfl (fun w _ => by rw [G.adj_comm])
        rw [hsym]
        linarith

end generic

section path

lemma path_nbr_sum (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : ∀ u v : Fin n, G.Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val) (w : Fin n) (g : ℕ → ℤ) :
    ∑ v : Fin n, (if G.Adj v w then g v.val else 0) =
      (if 1 ≤ w.val then g (w.val - 1) else 0) + (if w.val + 1 < n then g (w.val + 1) else 0) := by
  have h1 : ∀ v : Fin n, (if G.Adj v w then g v.val else 0) =
      (if v.val + 1 = w.val then g v.val else 0) + (if w.val + 1 = v.val then g v.val else 0) := by
    intro v
    by_cases h1 : v.val + 1 = w.val <;> by_cases h2 : w.val + 1 = v.val <;>
      simp [hG, h1, h2] <;> omega
  rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_add_distrib,
    Fin.sum_univ_eq_sum_range (fun i => if i + 1 = w.val then g i else 0),
    Fin.sum_univ_eq_sum_range (fun i => if w.val + 1 = i then g i else 0)]
  have hw := w.isLt
  congr 1
  · by_cases hw1 : 1 ≤ w.val
    · rw [if_pos hw1, Finset.sum_eq_single (w.val - 1)]
      · rw [if_pos (by omega)]
      · intro b _ hb; rw [if_neg (by omega)]
      · intro h; exfalso; apply h; simp; omega
    · rw [if_neg hw1]
      exact Finset.sum_eq_zero (fun i _ => if_neg (by omega))
  · by_cases hw1 : w.val + 1 < n
    · rw [if_pos hw1, Finset.sum_eq_single (w.val + 1)]
      · rw [if_pos rfl]
      · intro b _ hb; rw [if_neg (by omega)]
      · intro h; exfalso; apply h; simp; omega
    · rw [if_neg hw1]
      exact Finset.sum_eq_zero (fun i hi => if_neg (by simp at hi; omega))

lemma deg_path (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : ∀ u v : Fin n, G.Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val)
    (v : Fin n) [Fintype (G.neighborSet v)] :
    (G.degree v : ℤ) =
      (if 1 ≤ v.val then 1 else 0) + (if v.val + 1 < n then 1 else 0) := by
  rw [deg_eq_sum']
  have := path_nbr_sum n G hG v (fun _ => 1)
  simpa using this

end path




lemma W_closed (c : ℤ) (T : ℕ) :
    6 * ∑ t ∈ range T, ((t:ℤ) + 1) * (c - t) = (T:ℤ) * (T + 1) * (3 * c - 2 * T + 2) := by
  induction T with
  | zero => simp
  | succ T ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

lemma W (c : ℤ) (hc : 0 ≤ c) (T : ℕ) (g : ℕ → ℤ) (hg : ∀ t < T, g t ≤ c - t) :
    6 * ∑ t ∈ range T, ((t:ℤ) + 1) * g t ≤ c * (c + 1) * (c + 2) := by
  have h1 : ∑ t ∈ range T, ((t:ℤ) + 1) * g t ≤ ∑ t ∈ range T, ((t:ℤ) + 1) * (c - t) := by
    apply sum_le_sum; intro t ht
    exact mul_le_mul_of_nonneg_left (hg t (mem_range.1 ht)) (by positivity)
  have h2 := W_closed c T
  have h3 : (T:ℤ) * (T + 1) * (3 * c - 2 * T + 2) ≤ c * (c + 1) * (c + 2) := by
    have key : c * (c + 1) * (c + 2) - (T:ℤ) * (T + 1) * (3 * c - 2 * T + 2) =
        ((T:ℤ) - c) * ((T:ℤ) - c - 1) * (2 * T + c + 2) := by ring
    have hp : 0 ≤ ((T:ℤ) - c) * ((T:ℤ) - c - 1) := by
      rcases le_or_gt (T:ℤ) c with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by omega) (by omega)
    have : 0 ≤ ((T:ℤ) - c) * ((T:ℤ) - c - 1) * (2 * T + c + 2) := mul_nonneg hp (by positivity)
    linarith
  linarith

lemma cub_super (a b c : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a + b ≤ c) :
    a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) ≤ c * (c + 1) * (c + 2) := by
  have hd : 0 ≤ c - (a + b) := by linarith
  have hs : 0 ≤ a + b := by linarith
  have hcc : 0 ≤ c := by linarith
  nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) hs, mul_nonneg hd (mul_nonneg hcc hcc),
    mul_nonneg hd (mul_nonneg hcc hs), mul_nonneg hd (mul_nonneg hs hs), mul_nonneg hd hcc,
    mul_nonneg hd hs]

lemma seg (T : ℕ) (u x y : ℕ → ℤ) (e : ℤ) (he : e ≤ 0) (hx : ∀ t, 0 ≤ x t)
    (hrel : ∀ t < T, y t = x t + (if t = 0 then e else u (t-1) - u t) + (u (t+1) - u t))
    (huT : u T = 0)
    (hB : ∀ m < T, (m:ℤ) ≤ ∑ t ∈ range (m+1), y t) :
    6 * ∑ t ∈ range T, u t ≤
      (∑ t ∈ range T, x t) * ((∑ t ∈ range T, x t) + 1) * ((∑ t ∈ range T, x t) + 2) := by
  set c := ∑ t ∈ range T, x t with hc
  have hc0 : 0 ≤ c := sum_nonneg (fun t _ => hx t)
  have hF : ∀ m < T, u m - u (m+1) = ∑ t ∈ range (m+1), (x t - y t) + e := by
    intro m
    induction m with
    | zero =>
      intro h; have := hrel 0 h; simp at this ⊢; linarith
    | succ m ih =>
      intro h
      have h1 := hrel (m+1) h
      have ih' := ih (by omega)
      rw [sum_range_succ]
      simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at h1
      linarith
  have hAbel : ∀ T', ∑ t ∈ range T', u t =
      ∑ t ∈ range T', ((t:ℤ) + 1) * (u t - u (t+1)) + T' * u T' := by
    intro T'; induction T' with
    | zero => simp
    | succ T' ih => rw [sum_range_succ, sum_range_succ, ih]; push_cast; ring
  rw [hAbel T, huT, mul_zero, add_zero]
  apply W c hc0 T
  intro t ht
  rw [hF t ht]
  have h1 : ∑ s ∈ range (t+1), x s ≤ c :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) (fun i _ _ => hx i)
  have h2 := hB t ht
  rw [sum_sub_distrib]; linarith

lemma left_bound (n : ℕ) (U X Y : ℕ → ℤ) (hU : ∀ i, 0 ≤ U i) (hX : ∀ i, 0 ≤ X i)
    (hrel : ∀ i < n, Y i = X i + (if 1 ≤ i then U (i-1) - U i else 0) +
      (if i + 1 < n then U (i+1) - U i else 0))
    (hB : ∀ a m, a + m < n → (∀ t ≤ m, 0 < U (a+t)) → (m:ℤ) ≤ ∑ t ∈ range (m+1), Y (a+t)) :
    ∀ j, j < n → U j = 0 → 6 * ∑ i ∈ range j, U i ≤
      (∑ i ∈ range j, X i) * ((∑ i ∈ range j, X i) + 1) * ((∑ i ∈ range j, X i) + 2) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj hUj
  by_cases hz : ∃ z < j, U z = 0
  · obtain ⟨z0, hz0, hU0⟩ := hz
    set z := Nat.findGreatest (fun i => U i = 0) (j - 1) with hzdef
    have hzspec : U z = 0 := Nat.findGreatest_spec (P := fun i => U i = 0) (m := z0) (by omega) hU0
    have hzle : z ≤ j - 1 := Nat.findGreatest_le _
    have hgreat : ∀ i, z < i → i ≤ j - 1 → U i ≠ 0 := fun i h1 h2 => Nat.findGreatest_is_greatest h1 h2
    have hzlt : z < j := by omega
    have IH := ih z hzlt (by omega) hzspec
    set T := j - (z + 1) with hT
    have hjT : j = (z + 1) + T := by omega
    have hseg := seg T (fun t => U (z + 1 + t)) (fun t => X (z + 1 + t)) (fun t => Y (z + 1 + t))
      (U z - U (z + 1)) (by rw [hzspec]; linarith [hU (z+1)]) (fun t => hX _)
      (by
        intro t ht
        rw [hrel (z + 1 + t) (by omega), if_pos (by omega), if_pos (by omega)]
        by_cases ht0 : t = 0
        · subst ht0; simp
        · rw [if_neg ht0]
          have e1 : z + 1 + t - 1 = z + 1 + (t - 1) := by omega
          have e2 : z + 1 + t + 1 = z + 1 + (t + 1) := by omega
          rw [e1, e2])
      (by rw [← hjT]; exact hUj)
      (by
        intro m hm
        apply hB (z + 1) m (by omega)
        intro t ht
        have := hgreat (z + 1 + t) (by omega) (by omega)
        have := hU (z + 1 + t)
        omega)
    have hsplit : ∀ f : ℕ → ℤ, ∑ i ∈ range j, f i =
        ∑ i ∈ range z, f i + f z + ∑ t ∈ range T, f (z + 1 + t) := by
      intro f; rw [hjT, sum_range_add, sum_range_succ]
    rw [hsplit U, hsplit X, hzspec, add_zero]
    have hc1 : 0 ≤ ∑ i ∈ range z, X i := sum_nonneg (fun i _ => hX i)
    have hc2 : 0 ≤ ∑ t ∈ range T, X (z + 1 + t) := sum_nonneg (fun i _ => hX _)
    have hsup := cub_super (∑ i ∈ range z, X i) (∑ t ∈ range T, X (z + 1 + t))
      (∑ i ∈ range z, X i + X z + ∑ t ∈ range T, X (z + 1 + t)) hc1 hc2 (by linarith [hX z])
    linarith
  · push Not at hz
    have hseg := seg j U X Y 0 le_rfl hX
      (by
        intro t ht
        rw [hrel t (by omega), if_pos (show t + 1 < n by omega)]
        by_cases ht0 : t = 0
        · subst ht0; simp
        · rw [if_neg ht0, if_pos (by omega)])
      hUj
      (by
        intro m hm
        have := hB 0 m (by omega) (by
          intro t ht
          have h1 := hz t (by omega)
          have h2 := hU t
          simp only [zero_add]
          omega)
        simpa using this)
    exact hseg

lemma path_bound (n k : ℕ) (hn : n = k + 2) (U X Y : ℕ → ℤ) (hU : ∀ i, 0 ≤ U i)
    (hX : ∀ i, 0 ≤ X i)
    (hrel : ∀ i < n, Y i = X i + (if 1 ≤ i then U (i-1) - U i else 0) +
      (if i + 1 < n then U (i+1) - U i else 0))
    (hB : ∀ a m, a + m < n → (∀ t ≤ m, 0 < U (a+t)) → (m:ℤ) ≤ ∑ t ∈ range (m+1), Y (a+t))
    (hsumX : ∑ i ∈ range n, X i = k) (hsumY : ∑ i ∈ range n, Y i = k) :
    6 * ∑ i ∈ range n, U i ≤ (k:ℤ) * (k + 1) * (k + 2) := by
  have hz : ∃ z, z ≤ n - 1 ∧ U z = 0 := by
    by_contra hcon
    push Not at hcon
    have := hB 0 (n - 1) (by omega) (by
      intro t ht
      have h1 := hcon (0 + t) (by omega)
      have h2 := hU (0 + t)
      omega)
    have e : n - 1 + 1 = n := by omega
    simp only [zero_add, e] at this
    rw [hsumY] at this
    push_cast [hn] at this
    omega
  obtain ⟨z0, hz0, hU0⟩ := hz
  set j := Nat.findGreatest (fun i => U i = 0) (n - 1) with hjdef
  have hjspec : U j = 0 := Nat.findGreatest_spec (P := fun i => U i = 0) (m := z0) hz0 hU0
  have hjle : j ≤ n - 1 := Nat.findGreatest_le _
  have hgreat : ∀ i, j < i → i ≤ n - 1 → U i ≠ 0 := fun i h1 h2 => Nat.findGreatest_is_greatest h1 h2
  have hL := left_bound n U X Y hU hX hrel hB j (by omega) hjspec
  set T := n - 1 - j with hT
  have hnT : n = (j + 1) + T := by omega
  have hR := seg T (fun t => U (n - 1 - t)) (fun t => X (n - 1 - t)) (fun t => Y (n - 1 - t)) 0 le_rfl
    (fun t => hX _)
    (by
      intro t ht
      rw [hrel (n - 1 - t) (by omega), if_pos (by omega)]
      by_cases ht0 : t = 0
      · subst ht0
        rw [if_neg (by omega), if_pos rfl]
        have e1 : n - 1 - 0 - 1 = n - 1 - (0 + 1) := by omega
        rw [e1]; ring
      · rw [if_pos (by omega), if_neg ht0]
        have e1 : n - 1 - t - 1 = n - 1 - (t + 1) := by omega
        have e2 : n - 1 - t + 1 = n - 1 - (t - 1) := by omega
        rw [e1, e2]; ring)
    (by rw [show n - 1 - T = j by omega]; exact hjspec)
    (by
      intro m hm
      have h := hB (n - 1 - m) m (by omega) (by
        intro t ht
        have h1 := hgreat (n - 1 - m + t) (by omega) (by omega)
        have h2 := hU (n - 1 - m + t)
        omega)
      rw [← Finset.sum_range_reflect] at h
      convert h using 2
      rename_i t ht
      rw [mem_range] at ht
      congr 1; omega)
  have refl : ∀ f : ℕ → ℤ, ∑ t ∈ range T, f (n - 1 - t) = ∑ t ∈ range T, f (j + 1 + t) := by
    intro f
    rw [← Finset.sum_range_reflect]
    apply sum_congr rfl
    intro t ht
    rw [mem_range] at ht
    congr 1; omega
  rw [refl U] at hR
  rw [refl X] at hR
  have hsplit : ∀ f : ℕ → ℤ, ∑ i ∈ range n, f i = ∑ i ∈ range j, f i + f j + ∑ t ∈ range T, f (j + 1 + t) := by
    intro f; rw [hnT, sum_range_add, sum_range_succ]
  rw [hsplit U, hjspec, add_zero]
  have hXs := hsplit X
  rw [hsumX] at hXs
  have hc1 : 0 ≤ ∑ i ∈ range j, X i := sum_nonneg (fun i _ => hX i)
  have hc2 : 0 ≤ ∑ t ∈ range T, X (j + 1 + t) := sum_nonneg (fun i _ => hX _)
  have hsup := cub_super (∑ i ∈ range j, X i) (∑ t ∈ range T, X (j + 1 + t)) (k : ℤ) hc1 hc2
    (by linarith [hX j])
  linarith


section transfer

lemma interval_sum (n a m : ℕ) (h : a + m < n) (f : ℕ → ℤ) :
    ∑ w ∈ (univ.filter (fun w : Fin n => a ≤ w.val ∧ w.val ≤ a + m)), f w.val =
      ∑ t ∈ range (m+1), f (a + t) := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if a ≤ i ∧ i ≤ a + m then f i else 0),
    ← Finset.sum_filter]
  have e : (range n).filter (fun i => a ≤ i ∧ i ≤ a + m) = Ico a (a + (m+1)) := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [e, Finset.sum_Ico_eq_sum_range]
  simp

lemma count2 (m : ℕ) :
    ∑ t ∈ range (m+1), ((if 1 ≤ t then (1:ℤ) else 0) + (if t < m then 1 else 0)) = 2 * m := by
  rw [sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  have e1 : (range (m+1)).filter (fun t => 1 ≤ t) = Ico 1 (m+1) := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  have e2 : (range (m+1)).filter (fun t => t < m) = range m := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [e1, e2, Nat.card_Ico, card_range]
  push_cast; ring

lemma choose3 (k : ℕ) : (((k+2).choose 3 : ℕ) : ℤ) * 6 = (k:ℤ) * (k + 1) * (k + 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (k+2) 3
  have e : (k+2).descFactorial 3 = (k+2) * (k+1) * k := by
    simp [Nat.descFactorial]; ring
  rw [e] at h
  have h' : ((k+2) * (k+1) * k : ℕ) = 6 * (k+2).choose 3 := by
    rw [h]; simp [Nat.factorial]
  have h'' : (((k+2) * (k+1) * k : ℕ) : ℤ) = ((6 * (k+2).choose 3 : ℕ) : ℤ) := by rw [h']
  push_cast at h''
  linarith

lemma path_upper (k : ℕ) (G : SimpleGraph (Fin (k+2)))
    (hG : ∀ u v : Fin (k+2), G.Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val)
    (x y : Fin (k+2) → ℤ) (l : ℕ) (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = (k : ℤ))
    (h : Plays G x l y) : l ≤ (k+2).choose 3 := by
  obtain ⟨u, husum, hrel, hS⟩ := plays_count h
  have hy := plays_nonneg h hx
  have hysum := plays_sum h
  let U : ℕ → ℤ := fun i => if hi : i < k + 2 then (u ⟨i, hi⟩ : ℤ) else 0
  let X : ℕ → ℤ := fun i => if hi : i < k + 2 then x ⟨i, hi⟩ else 0
  let Y : ℕ → ℤ := fun i => if hi : i < k + 2 then y ⟨i, hi⟩ else 0
  have hUv : ∀ v : Fin (k+2), U v.val = u v := by intro v; simp [U, v.isLt]
  have hXv : ∀ v : Fin (k+2), X v.val = x v := by intro v; simp [X, v.isLt]
  have hYv : ∀ v : Fin (k+2), Y v.val = y v := by intro v; simp [Y, v.isLt]
  have hU : ∀ i, 0 ≤ U i := by intro i; simp only [U]; split_ifs <;> positivity
  have hX : ∀ i, 0 ≤ X i := by intro i; simp only [X]; split_ifs <;> simp [hx]
  have hsumX : ∑ i ∈ range (k+2), X i = k := by
    rw [← Fin.sum_univ_eq_sum_range]; simp only [hXv]; exact hsum
  have hsumY : ∑ i ∈ range (k+2), Y i = k := by
    rw [← Fin.sum_univ_eq_sum_range]; simp only [hYv]; rw [hysum]; exact hsum
  have hrel' : ∀ i < k + 2, Y i = X i + (if 1 ≤ i then U (i-1) - U i else 0) +
      (if i + 1 < k + 2 then U (i+1) - U i else 0) := by
    intro i hi
    have e := hrel ⟨i, hi⟩
    have hg : ∀ v : Fin (k+2), (if G.Adj v ⟨i, hi⟩ then
        ((u v : ℤ) - u ⟨i, hi⟩) else 0) =
        (if G.Adj v ⟨i, hi⟩ then (fun j => U j - U i) v.val else 0) := by
      intro v
      have h1 := hUv v
      have h2 := hUv ⟨i, hi⟩
      simp only at h2 ⊢
      rw [h1, h2]
    rw [Finset.sum_congr rfl (fun v _ => hg v), path_nbr_sum (k+2) G hG ⟨i, hi⟩ (fun j => U j - U i)] at e
    have h3 := hXv ⟨i, hi⟩
    have h4 := hYv ⟨i, hi⟩
    simp only at h3 h4 e ⊢
    rw [h4, h3, e]
    ring
  have hB : ∀ a m, a + m < k + 2 → (∀ t ≤ m, 0 < U (a+t)) →
      (m:ℤ) ≤ ∑ t ∈ range (m+1), Y (a+t) := by
    intro a m ham hpos
    set S := univ.filter (fun w : Fin (k+2) => a ≤ w.val ∧ w.val ≤ a + m) with hSdef
    have hSpos : ∀ v ∈ S, 0 < u v := by
      intro v hv
      rw [hSdef, mem_filter] at hv
      have := hpos (v.val - a) (by omega)
      rw [show a + (v.val - a) = v.val by omega, hUv] at this
      exact_mod_cast this
    have H := hS S hSpos
    have hy' : ∑ w ∈ S, y w = ∑ t ∈ range (m+1), Y (a + t) := by
      rw [← interval_sum (k+2) a m ham Y, hSdef]
      exact Finset.sum_congr rfl (fun w _ => (hYv w).symm)
    set F : ℕ → ℤ := fun j => (if 1 ≤ j then (if a ≤ j - 1 ∧ j - 1 ≤ a + m then (1:ℤ) else 0) else 0) +
          (if j + 1 < k + 2 then (if a ≤ j + 1 ∧ j + 1 ≤ a + m then (1:ℤ) else 0) else 0) with hF
    have hin : ∀ w ∈ S, ∑ v ∈ S, (if G.Adj v w then (1:ℤ) else 0) = F w.val := by
      intro w _
      rw [hSdef, Finset.sum_filter]
      have := path_nbr_sum (k+2) G hG w (fun j => if a ≤ j ∧ j ≤ a + m then (1:ℤ) else 0)
      rw [hF]
      beta_reduce
      rw [← this]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hadj : G.Adj v w
      · simp only [hadj, if_true]
      · simp only [hadj, if_false]; split_ifs <;> rfl
    rw [Finset.sum_congr rfl hin, hSdef, interval_sum (k+2) a m ham F] at H
    have hterm : ∀ t ∈ range (m+1), F (a + t) =
        (if 1 ≤ t then (1:ℤ) else 0) + (if t < m then 1 else 0) := by
      intro t ht
      rw [mem_range] at ht
      rw [hF]
      beta_reduce
      congr 1
      · by_cases h1 : 1 ≤ t
        · rw [if_pos h1, if_pos (by omega), if_pos (by omega)]
        · rw [if_neg h1]; split_ifs <;> first | rfl | omega
      · by_cases h1 : t < m
        · rw [if_pos h1, if_pos (by omega), if_pos (by omega)]
        · rw [if_neg h1]; split_ifs <;> first | rfl | omega
    rw [Finset.sum_congr rfl hterm, count2, ← hSdef, hy'] at H
    linarith
  have key := path_bound (k+2) k rfl U X Y hU hX hrel' hB hsumX hsumY
  have hUsum : ∑ i ∈ range (k+2), U i = (l : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range]; simp only [hUv]; rw [← husum]; push_cast; rfl
  rw [hUsum] at key
  have hc := choose3 k
  have : (l : ℤ) ≤ (((k+2).choose 3 : ℕ) : ℤ) := by linarith
  exact_mod_cast this

end transfer

section lower

variable {n : ℕ}

def ind (n a b : ℕ) : Fin n → ℤ := fun w => if a ≤ w.val ∧ w.val < b then 1 else 0
def pt (n c : ℕ) : Fin n → ℤ := fun w => if w.val = c then 1 else 0

lemma ind_nonneg (n a b : ℕ) : ∀ i, 0 ≤ ind n a b i := by
  intro i; unfold ind; split_ifs <;> norm_num
lemma pt_nonneg (n c : ℕ) : ∀ i, 0 ≤ pt n c i := by
  intro i; unfold pt; split_ifs <;> norm_num

def sweepState (n m i : ℕ) : Fin n → ℤ := fun w =>
  ind n 0 (m+1) w + (if 1 ≤ i then pt n i w - pt n (i-1) w else 0)

lemma sweep_step (m i : ℕ) (hm : m + 1 < n) (hi : i ≤ m) :
    (((SimpleGraph.pathGraph n).degree ⟨i, by omega⟩ : ℕ) : ℤ) ≤ sweepState n m i ⟨i, by omega⟩ ∧
    fire (SimpleGraph.pathGraph n) (sweepState n m i) ⟨i, by omega⟩ = sweepState n m (i+1) := by
  constructor
  · rw [deg_path n _ (fun _ _ => SimpleGraph.pathGraph_adj)]
    simp only [sweepState, ind, pt]
    split_ifs <;> omega
  · funext w
    unfold fire
    rw [deg_path n _ (fun _ _ => SimpleGraph.pathGraph_adj)]
    simp only [sweepState, ind, pt, SimpleGraph.pathGraph_adj, Fin.ext_iff]
    split_ifs <;> omega

lemma sweep (m : ℕ) (hm : m + 1 < n) (z : Fin n → ℤ) (hz : ∀ i, 0 ≤ z i) :
    Plays (SimpleGraph.pathGraph n) (ind n 0 (m+1) + z) (m+1) (ind n 0 m + pt n (m+1) + z) := by
  have hr : ∀ r ≤ m + 1, Plays (SimpleGraph.pathGraph n) (sweepState n m (m + 1 - r) + z) r
      (sweepState n m (m+1) + z) := by
    intro r
    induction r with
    | zero => intro _; exact Plays.nil _
    | succ r ih =>
      intro hr
      have hi : m + 1 - (r + 1) ≤ m := by omega
      obtain ⟨hleg, hfire⟩ := sweep_step (n := n) m (m + 1 - (r+1)) hm hi
      refine Plays.cons ⟨m + 1 - (r+1), by omega⟩ ?_ ?_
      · simp only [Pi.add_apply]; linarith [hz ⟨m + 1 - (r+1), by omega⟩]
      · rw [fire_add, hfire, show m + 1 - (r + 1) + 1 = m + 1 - r by omega]
        exact ih (by omega)
  have h := hr (m+1) le_rfl
  have e1 : sweepState n m (m + 1 - (m + 1)) = ind n 0 (m+1) := by
    funext w; simp [sweepState]
  have e2 : sweepState n m (m+1) = ind n 0 m + pt n (m+1) := by
    funext w; simp only [sweepState, ind, pt, Pi.add_apply]; split_ifs <;> omega
  rw [e1, e2] at h
  exact h

lemma stageQ (m : ℕ) (hm : m < n) : ∀ z : Fin n → ℤ, (∀ i, 0 ≤ z i) →
    Plays (SimpleGraph.pathGraph n) (ind n 0 m + z) ((m+1).choose 2) (ind n 1 (m+1) + z) := by
  induction m with
  | zero =>
    intro z hz
    have e1 : ind n 0 0 = ind n 1 1 := by funext w; simp only [ind]; split_ifs <;> omega
    rw [e1]; exact Plays.nil _
  | succ m ih =>
    intro z hz
    have h1 := sweep (n := n) m (by omega) z hz
    have h2 := ih (by omega) (pt n (m+1) + z) (fun i => by
      have := pt_nonneg n (m+1) i; have := hz i; simp only [Pi.add_apply]; linarith)
    have e1 : ind n 0 m + pt n (m+1) + z = ind n 0 m + (pt n (m+1) + z) := by ring
    have e2 : ind n 1 (m+1) + (pt n (m+1) + z) = ind n 1 (m+1+1) + z := by
      funext w; simp only [ind, pt, Pi.add_apply]; split_ifs <;> omega
    rw [e1] at h1
    rw [e2] at h2
    have h3 := plays_append h1 h2
    have e3 : m + 1 + (m + 1).choose 2 = (m + 1 + 1).choose 2 := by
      rw [Nat.choose_succ_succ (m+1) 1, Nat.choose_one_right]
    rw [e3] at h3
    exact h3

def chips0 (n j : ℕ) : Fin n → ℤ := fun w => if w.val = 0 then (j : ℤ) else 0

lemma stageL (j : ℕ) (hj : j + 1 < n) : ∀ z : Fin n → ℤ, (∀ i, 0 ≤ z i) →
    Plays (SimpleGraph.pathGraph n) (chips0 n j + z) ((j+2).choose 3) (ind n 1 (j+1) + z) := by
  induction j with
  | zero =>
    intro z hz
    have e1 : chips0 n 0 = ind n 1 1 := by
      funext w; simp only [chips0, ind]; split_ifs <;> first | rfl | omega | simp
    rw [e1]; exact Plays.nil _
  | succ j ih =>
    intro z hz
    have h1 := ih (by omega) (pt n 0 + z) (fun i => by
      have := pt_nonneg n 0 i; have := hz i; simp only [Pi.add_apply]; linarith)
    have h2 := stageQ (n := n) (j+1) (by omega) z hz
    have e1 : chips0 n (j+1) + z = chips0 n j + (pt n 0 + z) := by
      funext w; simp only [chips0, pt, Pi.add_apply]; split_ifs <;> push_cast <;> ring
    have e2 : ind n 1 (j+1) + (pt n 0 + z) = ind n 0 (j+1) + z := by
      funext w; simp only [ind, pt, Pi.add_apply]; split_ifs <;> first | omega | ring
    rw [e2] at h1
    rw [e1]
    have h3 := plays_append h1 h2
    have e3 : (j + 2).choose 3 + (j + 1 + 1).choose 2 = (j + 1 + 2).choose 3 := by
      rw [show j + 1 + 2 = (j + 2) + 1 by ring, Nat.choose_succ_succ (j+2) 2, add_comm]
    rw [e3] at h3
    exact h3

lemma path_mem (k : ℕ) : (k+2).choose 3 ∈ lengths (SimpleGraph.pathGraph (k+2)) k := by
  refine ⟨chips0 (k+2) k, ind (k+2) 1 (k+1), ?_, ?_, ?_⟩
  · intro i; simp only [chips0]; split_ifs <;> simp
  · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (k+2))]
    · simp [chips0]
    · intro b _ hb; simp only [chips0]; rw [if_neg]; intro h; apply hb; exact Fin.ext h
    · intro h; exact absurd (Finset.mem_univ _) h
  · have h := stageL (n := k+2) k (by omega) 0 (fun _ => le_rfl)
    simpa using h

end lower

def cfg (k t : ℕ) : Fin (k+2) → ℤ := fun w => if w = 1 then (t:ℤ) else if w = 0 then ((k:ℤ) - t) else 0

section star

variable (k : ℕ) (G : SimpleGraph (Fin (k+2)))
  (hG : ∀ x y : Fin (k+2), G.Adj x y ↔ x ≠ y ∧ (x = 0 ∨ y = 0))
include hG

lemma star_deg_center [Fintype (G.neighborSet 0)] : (G.degree 0 : ℤ) = k + 1 := by
  rw [deg_eq_sum]
  have h : ∀ u : Fin (k+2), (if G.Adj 0 u then (1:ℤ) else 0) = 1 - (if u = 0 then 1 else 0) := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp [hG]
    · simp [hG, hu, Ne.symm hu]
  rw [Finset.sum_congr rfl (fun u _ => h u), Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ 0,
    if_pos (Finset.mem_univ _)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast; ring

lemma star_deg_leaf (v : Fin (k+2)) (hv : v ≠ 0) [Fintype (G.neighborSet v)] :
    (G.degree v : ℤ) = 1 := by
  rw [deg_eq_sum]
  have h : ∀ u : Fin (k+2), (if G.Adj v u then (1:ℤ) else 0) = (if u = 0 then 1 else 0) := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp [hG, hv]
    · simp [hG, hv, hu]
  rw [Finset.sum_congr rfl (fun u _ => h u), Finset.sum_ite_eq' Finset.univ 0, if_pos (Finset.mem_univ _)]

lemma star_upper {x y : Fin (k+2) → ℤ} {l : ℕ} (h : Plays G x l y) :
    (∀ i, 0 ≤ x i) → ∑ i, x i = (k:ℤ) → (l:ℤ) ≤ ∑ i, x i - x 0 := by
  induction h with
  | nil x =>
    intro hx _
    have := Finset.single_le_sum (fun i _ => hx i) (Finset.mem_univ (0 : Fin (k+2)))
    push_cast; linarith
  | @cons x y l v legal tail ih =>
    intro hx hs
    have hv : v ≠ 0 := by
      rintro rfl
      rw [star_deg_center k G hG] at legal
      have := Finset.single_le_sum (fun i _ => hx i) (Finset.mem_univ (0 : Fin (k+2)))
      linarith
    have h1 := ih (fire_nonneg _ x v hx legal) (by rw [fire_sum]; exact hs)
    rw [fire_sum] at h1
    have h0 : fire G x v 0 = x 0 + 1 := by
      unfold fire
      rw [if_neg (Ne.symm hv), if_pos (by rw [hG]; exact ⟨hv, Or.inr rfl⟩)]
      ring
    rw [h0] at h1
    push_cast
    linarith

omit hG in
lemma one_ne_zero' : (1 : Fin (k+2)) ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this

lemma star_play : ∀ t ≤ k, Plays G (cfg k t) t (cfg k 0) := by
  intro t
  induction t with
  | zero => intro _; exact Plays.nil _
  | succ t ih =>
    intro ht
    have h10 := one_ne_zero' k
    refine Plays.cons 1 ?_ ?_
    · rw [star_deg_leaf k G hG 1 h10]; simp only [cfg, if_pos rfl]; push_cast; linarith
    · have e : fire G (cfg k (t+1)) 1 = cfg k t := by
        funext w
        unfold fire cfg
        by_cases hw1 : w = 1
        · subst hw1
          rw [star_deg_leaf k G hG 1 h10]
          have : ¬ G.Adj 1 1 := SimpleGraph.irrefl _
          simp only [if_pos rfl, if_neg this, if_neg h10]; push_cast; ring
        · by_cases hw0 : w = 0
          · subst hw0
            have : G.Adj 1 0 := by
              rw [hG]; exact ⟨h10, Or.inr rfl⟩
            simp only [if_neg (Ne.symm h10), if_pos rfl, if_pos this]; push_cast; ring
          · have : ¬ G.Adj 1 w := by
              rw [hG]; push Not; intro _; exact ⟨h10, hw0⟩
            simp only [if_neg hw1, if_neg hw0, if_neg this]; ring
      rw [e]; exact ih (by omega)

lemma star_mem : k ∈ lengths G k := by
  have e : cfg k k = fun w => if w = 1 then (k:ℤ) else 0 := by
    funext w; unfold cfg; split_ifs <;> simp
  refine ⟨cfg k k, cfg k 0, ?_, ?_, star_play k G hG k le_rfl⟩
  · intro i; rw [e]; dsimp only; split_ifs <;> simp
  · rw [e, Finset.sum_ite_eq' Finset.univ 1, if_pos (Finset.mem_univ _)]

end star

section trees
variable {V : Type} [Fintype V] [DecidableEq V]

lemma crit_tree (G : SimpleGraph V) (hG : G.IsTree) : criticalOrder G = 1 := by
  unfold criticalOrder
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨G, le_rfl, hG⟩, fun ⟨T, hle, hT⟩ => ?_⟩
  have hmin := SimpleGraph.isTree_iff_minimal_connected.1 hG
  have h2 : G ≤ T := hmin.2 hT.connected hle
  exact Subtype.ext (le_antisymm hle h2)

end trees

lemma path_tree (k : ℕ) : (SimpleGraph.pathGraph (k+2)).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.pathGraph_connected (k+1), ?_⟩
  have hs := SimpleGraph.sum_degrees_eq_twice_card_edges (SimpleGraph.pathGraph (k+2))
  have hd : (∑ v, ((SimpleGraph.pathGraph (k+2)).degree v : ℤ)) = 2 * ((k:ℤ) + 1) := by
    simp only [deg_path (k+2) _ (fun _ _ => SimpleGraph.pathGraph_adj)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => (if 1 ≤ i then (1:ℤ) else 0) + (if i + 1 < k + 2 then 1 else 0))]
    have e : ∀ i ∈ range (k+2), ((if 1 ≤ i then (1:ℤ) else 0) + (if i + 1 < k + 2 then 1 else 0)) =
        ((if 1 ≤ i then (1:ℤ) else 0) + (if i < k + 1 then 1 else 0)) := by
      intro i _; congr 1; split_ifs <;> first | rfl | omega
    rw [Finset.sum_congr rfl e]
    have := count2 (k+1)
    push_cast at this
    exact this
  have hs' : ((∑ v, (SimpleGraph.pathGraph (k+2)).degree v : ℕ) : ℤ) = 2 * ((k:ℤ) + 1) := by
    push_cast; exact hd
  rw [hs] at hs'
  push_cast at hs'
  have hE : (SimpleGraph.pathGraph (k+2)).edgeFinset.card = k + 1 := by omega
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  convert congrArg (· + 1) hE using 2

end E14C

open OMA.S_mo_178545 in
theorem OMA.solution : type_of% @OMA.S_mo_178545.main := by
  intro k
  dsimp only
  refine ⟨E14C.crit_tree _ (E14C.path_tree k), E14C.crit_tree _ (SimpleGraph.isTree_starGraph _),
    ⟨E14C.path_mem k, ?_⟩, ⟨E14C.star_mem k _ (fun _ _ => SimpleGraph.starGraph_adj), ?_⟩⟩
  · rintro l ⟨x, y, hx, hs, hp⟩
    exact E14C.path_upper k _ (fun _ _ => SimpleGraph.pathGraph_adj) x y l hx hs hp
  · rintro l ⟨x, y, hx, hs, hp⟩
    have h1 := E14C.star_upper k _ (fun _ _ => SimpleGraph.starGraph_adj) hp hx hs
    have h2 := hx 0
    have : (l:ℤ) ≤ k := by linarith
    exact_mod_cast this
