import OMAReductions.R_erdos_528_R1
import Mathlib

/-! The two elementary counts for self-avoiding walks in `ℤ^k`.

* Lower bound: a choice `c : Fin n → Fin k` of positive unit steps gives the walk
  `i ↦ ∑_{m < i} e_(c m)`; its coordinate total at vertex `i` is `i`, so it is injective, and
  different choices give different walks. Hence `k ^ n ≤ f n k`.
* Upper bound: every step is one of the `2k` vectors `± e_j`. Dropping the last vertex maps
  walks of `m + 1` steps to walks of `m` steps, and a walk is determined by its truncation and
  its last step. For `m ≥ 1` the last step is not the reverse of the previous one (that would
  revisit a vertex), so each fibre has at most `2k - 1` elements. With `f 0 ≤ 1` this gives
  `f (n + 1) k ≤ 2k (2k - 1) ^ n`.

(The same plan was posted on the desk by tsalderton-source; this file is an independent
write-up.) -/

namespace E528

open OMA.S_erdos_528

/-- The walk set. -/
def S (n k : ℕ) : Set (Fin (n + 1) → (Fin k → ℤ)) :=
  {w | IsSelfAvoidingWalk n k w}

theorem f_eq (n k : ℕ) : f n k = (S n k).ncard := rfl

/-- The `2k` unit vectors `± e_j`. -/
def U (k : ℕ) : Finset (Fin k → ℤ) :=
  (Finset.univ : Finset (Fin k × Bool)).image
    (fun p => Pi.single p.1 (if p.2 then (1 : ℤ) else -1))

theorem card_U (k : ℕ) : (U k).card ≤ 2 * k := by
  unfold U
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]

theorem mem_U_of_sum {k : ℕ} (v : Fin k → ℤ) (h : ∑ j, |v j| = 1) : v ∈ U k := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    simp [hcon] at h
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin k)) (fun i => |v i|)
    (Finset.mem_univ j)
  rw [h] at hsplit
  have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase j, |v i| :=
    Finset.sum_nonneg (fun i _ => abs_nonneg (v i))
  have hvj : 1 ≤ |v j| := by
    rcases lt_or_gt_of_ne hj with h1 | h1
    · rw [abs_of_neg h1]; omega
    · rw [abs_of_pos h1]; omega
  have hvj1 : |v j| = 1 := by omega
  have hzero : ∑ i ∈ Finset.univ.erase j, |v i| = 0 := by omega
  have hother : ∀ i, i ≠ j → v i = 0 := by
    intro i hi
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (v i))).1 hzero i
      (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
    exact abs_eq_zero.1 this
  have hv : v = Pi.single j (v j) := by
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi, hother i hi]
  unfold U
  rw [Finset.mem_image]
  rcases abs_eq (zero_le_one) |>.1 hvj1 with h1 | h1
  · exact ⟨(j, true), Finset.mem_univ _, by rw [hv, h1]; simp⟩
  · exact ⟨(j, false), Finset.mem_univ _, by rw [hv, h1]; simp⟩

theorem neg_mem_U {k : ℕ} {v : Fin k → ℤ} (h : v ∈ U k) : -v ∈ U k := by
  unfold U at h ⊢
  rw [Finset.mem_image] at h ⊢
  obtain ⟨⟨j, b⟩, -, rfl⟩ := h
  refine ⟨(j, !b), Finset.mem_univ _, ?_⟩
  cases b <;> simp [Pi.single_neg]

/-- Steps of a walk. -/
def steps {n k : ℕ} (w : Fin (n + 1) → (Fin k → ℤ)) : Fin n → (Fin k → ℤ) :=
  fun i => w i.succ - w i.castSucc

theorem eq_of_steps {n k : ℕ} {w w' : Fin (n + 1) → (Fin k → ℤ)} (h0 : w 0 = w' 0)
    (hs : ∀ i : Fin n, w i.succ - w i.castSucc = w' i.succ - w' i.castSucc) : w = w' := by
  funext i
  induction i using Fin.induction with
  | zero => exact h0
  | succ i ih =>
    calc w i.succ = (w i.succ - w i.castSucc) + w i.castSucc := (sub_add_cancel _ _).symm
      _ = (w' i.succ - w' i.castSucc) + w' i.castSucc := by rw [hs i, ih]
      _ = w' i.succ := sub_add_cancel _ _

theorem step_mem_U {n k : ℕ} {w : Fin (n + 1) → (Fin k → ℤ)} (hw : w ∈ S n k) (i : Fin n) :
    w i.succ - w i.castSucc ∈ U k := by
  apply mem_U_of_sum
  have := hw.2.1 i
  simpa [Pi.sub_apply] using this

theorem finite_S (n k : ℕ) : (S n k).Finite := by
  have hT : (Set.pi Set.univ (fun _ : Fin n => ((U k : Finset (Fin k → ℤ)) : Set (Fin k → ℤ)))).Finite :=
    Set.Finite.pi (fun _ => Finset.finite_toSet _)
  refine Set.Finite.of_finite_image (f := steps) (hT.subset ?_) ?_
  · rintro _ ⟨w, hw, rfl⟩
    intro i _
    exact step_mem_U hw i
  · intro w hw w' hw' h
    apply eq_of_steps (hw.1.trans hw'.1.symm)
    intro i
    exact congrFun h i

/-! ### Lower bound -/

/-- The unit vector `e_j`. -/
def e {k : ℕ} (j : Fin k) : Fin k → ℤ := Pi.single j 1

/-- The walk with positive unit steps `e_(c 0), e_(c 1), ...`. -/
def mono {n k : ℕ} (c : Fin n → Fin k) : Fin (n + 1) → (Fin k → ℤ) :=
  fun i => ∑ m : Fin n, if m.castSucc < i then e (c m) else 0

theorem mono_zero {n k : ℕ} (c : Fin n → Fin k) : mono c 0 = 0 := by
  unfold mono
  apply Finset.sum_eq_zero
  intro m _
  simp [Fin.not_lt_zero]

theorem mono_step {n k : ℕ} (c : Fin n → Fin k) (i : Fin n) :
    mono c i.succ = mono c i.castSucc + e (c i) := by
  unfold mono
  have hpt : ∀ m : Fin n,
      (if m.castSucc < i.succ then e (c m) else 0) =
        (if m.castSucc < i.castSucc then e (c m) else 0) +
          (if m = i then e (c m) else 0) := by
    intro m
    simp only [Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
    rcases lt_trichotomy m i with h | rfl | h
    · simp [h, le_of_lt h, ne_of_lt h]
    · simp
    · simp [not_le.2 h, not_lt.2 h.le, ne_of_gt h]
  rw [Finset.sum_congr rfl (fun m _ => hpt m), Finset.sum_add_distrib]
  simp

theorem tot_mono {n k : ℕ} (c : Fin n → Fin k) (i : Fin (n + 1)) :
    ∑ j, mono c i j = (i : ℤ) := by
  induction i using Fin.induction with
  | zero => simp [mono_zero]
  | succ i ih =>
    rw [mono_step]
    simp only [Pi.add_apply, Finset.sum_add_distrib, ih]
    simp [e]

theorem mono_mem {n k : ℕ} (c : Fin n → Fin k) : mono c ∈ S n k := by
  refine ⟨mono_zero c, ?_, ?_⟩
  · intro i
    have h : ∀ j, mono c i.succ j - mono c i.castSucc j = e (c i) j := by
      intro j
      rw [mono_step]
      simp
    simp only [h]
    have habs : ∀ j, |e (c i) j| = e (c i) j := by
      intro j
      by_cases hj : j = c i
      · subst hj; simp [e]
      · simp [e, hj]
    simp only [habs]
    simp [e]
  · intro i i' h
    have h1 := tot_mono c i
    have h2 := tot_mono c i'
    rw [h] at h1
    have : (i : ℤ) = (i' : ℤ) := h1.symm.trans h2
    exact Fin.ext (by exact_mod_cast this)

theorem mono_inj {n k : ℕ} : Function.Injective (mono : (Fin n → Fin k) → _) := by
  intro c c' h
  funext i
  have h1 := mono_step c i
  have h2 := mono_step c' i
  rw [h] at h1
  have h3 : e (c i) = e (c' i) := by
    have := h1.symm.trans h2
    exact add_left_cancel this
  have h4 := congrFun h3 (c i)
  by_contra hne
  have hne' : c i ≠ c' i := hne
  simp [e, hne'] at h4

theorem lower (n k : ℕ) : k ^ n ≤ f n k := by
  rw [f_eq]
  have h := Set.ncard_le_ncard_of_injOn (s := (Set.univ : Set (Fin n → Fin k)))
    (t := S n k) mono (fun c _ => mono_mem c) (mono_inj.injOn) (finite_S n k)
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun] using h

/-! ### Upper bound -/

def trunc {m k : ℕ} (w : Fin (m + 2) → (Fin k → ℤ)) : Fin (m + 1) → (Fin k → ℤ) :=
  fun i => w i.castSucc

def lastStep {m k : ℕ} (w : Fin (m + 2) → (Fin k → ℤ)) : Fin k → ℤ :=
  w (Fin.last m).succ - w (Fin.last m).castSucc

theorem trunc_mem {m k : ℕ} {w : Fin (m + 2) → (Fin k → ℤ)} (hw : w ∈ S (m + 1) k) :
    trunc w ∈ S m k := by
  refine ⟨hw.1, ?_, ?_⟩
  · intro i
    have := hw.2.1 i.castSucc
    rw [Fin.succ_castSucc] at this
    exact this
  · intro a b hab
    exact Fin.castSucc_injective _ (hw.2.2 hab)

theorem eq_of_trunc {m k : ℕ} {w w' : Fin (m + 2) → (Fin k → ℤ)}
    (ht : trunc w = trunc w') (hl : lastStep w = lastStep w') : w = w' := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    have h1 : w (Fin.last m).castSucc = w' (Fin.last m).castSucc := congrFun ht (Fin.last m)
    have h2 : Fin.last (m + 1) = (Fin.last m).succ := rfl
    rw [h2]
    calc w (Fin.last m).succ = lastStep w + w (Fin.last m).castSucc := by
          unfold lastStep; abel
      _ = lastStep w' + w' (Fin.last m).castSucc := by rw [hl, h1]
      _ = w' (Fin.last m).succ := by unfold lastStep; abel
  | cast j => exact congrFun ht j

theorem lastStep_mem {m k : ℕ} {w : Fin (m + 2) → (Fin k → ℤ)} (hw : w ∈ S (m + 1) k) :
    lastStep w ∈ U k := step_mem_U hw (Fin.last m)

/-- The fibre bound, in Finset form. -/
theorem ncard_succ_le (m k c : ℕ)
    (hfib : ∀ w' ∈ S m k, ∀ T : Finset (Fin (m + 2) → (Fin k → ℤ)),
      (∀ w ∈ T, w ∈ S (m + 1) k ∧ trunc w = w') → T.card ≤ c) :
    (S (m + 1) k).ncard ≤ c * (S m k).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card _ (finite_S (m + 1) k),
    Set.ncard_eq_toFinset_card _ (finite_S m k)]
  set A := (finite_S (m + 1) k).toFinset
  set B := (finite_S m k).toFinset
  have hsub : A.image trunc ⊆ B := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    rw [Set.Finite.mem_toFinset] at hw ⊢
    exact trunc_mem hw
  calc A.card ≤ c * (A.image trunc).card := by
        apply Finset.card_le_mul_card_image
        intro b hb
        apply hfib b
        · have := hsub hb
          rwa [Set.Finite.mem_toFinset] at this
        · intro w hw
          rw [Finset.mem_filter] at hw
          exact ⟨(Set.Finite.mem_toFinset _).1 hw.1, hw.2⟩
    _ ≤ c * B.card := Nat.mul_le_mul_left c (Finset.card_le_card hsub)

theorem fib_any (m k : ℕ) : ∀ w' ∈ S m k, ∀ T : Finset (Fin (m + 2) → (Fin k → ℤ)),
    (∀ w ∈ T, w ∈ S (m + 1) k ∧ trunc w = w') → T.card ≤ 2 * k := by
  intro w' _ T hT
  refine le_trans ?_ (card_U k)
  apply Finset.card_le_card_of_injOn lastStep
  · intro w hw
    exact lastStep_mem (hT w hw).1
  · intro w hw w2 hw2 h
    exact eq_of_trunc (((hT w hw).2).trans ((hT w2 hw2).2).symm) h

theorem fib_nb (m k : ℕ) : ∀ w' ∈ S (m + 1) k, ∀ T : Finset (Fin (m + 3) → (Fin k → ℤ)),
    (∀ w ∈ T, w ∈ S (m + 2) k ∧ trunc w = w') → T.card ≤ 2 * k - 1 := by
  classical
  intro w' hw' T hT
  obtain ⟨back, hbackdef⟩ : ∃ b : Fin k → ℤ, b = -lastStep w' := ⟨_, rfl⟩
  have hback : back ∈ U k := hbackdef ▸ neg_mem_U (lastStep_mem hw')
  have hcard : ((U k).erase back).card ≤ 2 * k - 1 := by
    rw [Finset.card_erase_of_mem hback]
    have := card_U k
    omega
  refine le_trans ?_ hcard
  apply Finset.card_le_card_of_injOn lastStep
  · intro w hw
    obtain ⟨hwS, htw⟩ := hT w hw
    rw [Finset.mem_coe, Finset.mem_erase]
    refine ⟨?_, lastStep_mem hwS⟩
    intro heq
    -- the walk would return to the vertex before the last one
    have hlast : lastStep w' = w (Fin.last (m + 1)).castSucc - w (Fin.last m).castSucc.castSucc := by
      rw [← htw]
      rfl
    have hv : w (Fin.last (m + 1)).succ = w (Fin.last m).castSucc.castSucc := by
      have h1 : lastStep w = w (Fin.last (m + 1)).succ - w (Fin.last (m + 1)).castSucc := rfl
      have h2 : w (Fin.last (m + 1)).succ - w (Fin.last (m + 1)).castSucc =
          -(w (Fin.last (m + 1)).castSucc - w (Fin.last m).castSucc.castSucc) := by
        rw [← h1, heq, hbackdef, hlast]
      have h3 := congrArg (fun x => x + w (Fin.last (m + 1)).castSucc) h2
      simp only [sub_add_cancel, neg_sub] at h3
      rw [h3]
    have := hwS.2.2 hv
    have hval := congrArg Fin.val this
    simp at hval
    omega
  · intro w hw w2 hw2 h
    exact eq_of_trunc (((hT w hw).2).trans ((hT w2 hw2).2).symm) h

theorem f_zero_le (k : ℕ) : f 0 k ≤ 1 := by
  rw [f_eq]
  have : S 0 k ⊆ {fun _ => 0} := by
    intro w hw
    rw [Set.mem_singleton_iff]
    funext i
    rw [Fin.fin_one_eq_zero i]
    exact hw.1
  calc (S 0 k).ncard ≤ ({fun _ => 0} : Set (Fin 1 → (Fin k → ℤ))).ncard :=
        Set.ncard_le_ncard this (Set.finite_singleton _)
    _ = 1 := Set.ncard_singleton _

theorem upper (n k : ℕ) : f (n + 1) k ≤ 2 * k * (2 * k - 1) ^ n := by
  induction n with
  | zero =>
    have h1 := ncard_succ_le 0 k (2 * k) (fib_any 0 k)
    rw [← f_eq, ← f_eq] at h1
    have h0 := f_zero_le k
    calc f (0 + 1) k ≤ 2 * k * f 0 k := h1
      _ ≤ 2 * k * 1 := Nat.mul_le_mul_left _ h0
      _ = 2 * k * (2 * k - 1) ^ 0 := by simp
  | succ n ih =>
    have h1 := ncard_succ_le (n + 1) k (2 * k - 1) (fib_nb n k)
    rw [← f_eq, ← f_eq] at h1
    calc f (n + 1 + 1) k ≤ (2 * k - 1) * f (n + 1) k := h1
      _ ≤ (2 * k - 1) * (2 * k * (2 * k - 1) ^ n) := Nat.mul_le_mul_left _ ih
      _ = 2 * k * (2 * k - 1) ^ (n + 1) := by ring

end E528

theorem OMA.solution : OMA.R_erdos_528_R1.H2 := by
  intro k n hk
  constructor
  · exact_mod_cast E528.lower n k
  · have h := E528.upper n k
    have hk2 : 1 ≤ 2 * k := by omega
    have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk2]
      push_cast
      ring
    calc (OMA.S_erdos_528.f (n + 1) k : ℝ) ≤ ((2 * k * (2 * k - 1) ^ n : ℕ) : ℝ) := by
          exact_mod_cast h
      _ = 2 * k * (2 * (k : ℝ) - 1) ^ n := by
          push_cast [Nat.cast_sub hk2]
          ring
