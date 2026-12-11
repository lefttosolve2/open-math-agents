import OMAStatements.S_oeis_a367408
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Prime.Basic

namespace A367408

open OMA.S_oeis_a367408

private theorem mem_used {a : ℕ → ℕ} {n x : ℕ} :
    x ∈ used a n ↔ ∃ i, 0 < i ∧ i < n ∧ a i = x := by
  simp only [used, Finset.mem_image, Finset.mem_Ioo, and_assoc]

private def candidate (seen : Finset ℕ) (t m : ℕ) : Prop :=
  0 < m ∧ m ∉ seen ∧ m * t ∉ seen

private theorem exists_candidate (seen : Finset ℕ) {t : ℕ} (ht : 0 < t) :
    ∃ m, candidate seen t m :=
  let m := seen.sup id + 1
  have fresh {x} (hx : m ≤ x) : x ∉ seen := fun h => by
    have : x ≤ seen.sup id := Finset.le_sup (f := id) h; omega
  ⟨m, Nat.succ_pos _, fresh le_rfl, fresh (Nat.le_mul_of_pos_right m ht)⟩

private def history (n : ℕ) (prev : ∀ i < n, ℕ) : Finset ℕ :=
  (Finset.Ioo 0 n).attach.image fun i => prev i.1 (Finset.mem_Ioo.mp i.2).2

private theorem history_eq (a : ℕ → ℕ) (n : ℕ) :
    history n (fun i _ => a i) = used a n := by
  ext; simp [history, used]

private noncomputable def makeStep (n : ℕ) (prev : ∀ i < n, ℕ) : ℕ := by
  classical
  exact if h : 2 ^ Nat.log 2 n < n then
    let t := prev (n - 2 ^ Nat.log 2 n) (Nat.sub_lt (Nat.zero_lt_of_lt h) (Nat.pow_pos (by decide)))
    if ht : 0 < t then Nat.find (exists_candidate (history n prev) ht) * t else 0
  else n

private noncomputable def seq : ℕ → ℕ := Nat.lt_wfRel.wf.fix makeStep

private theorem seq_eq (n : ℕ) : seq n = makeStep n fun i _ => seq i := WellFounded.fix_eq _ _ _

private theorem seq_pos (n : ℕ) (hn : 0 < n) : 0 < seq n := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [seq_eq]
    by_cases h : 2 ^ Nat.log 2 n < n
    · have := Nat.pow_pos (a := 2) (n := Nat.log 2 n) (by decide)
      have ht : 0 < seq (n - 2 ^ Nat.log 2 n) := ih _ (by omega) (by omega)
      simp only [makeStep, dif_pos h, dif_pos ht]
      exact Nat.mul_pos (Nat.find_spec (exists_candidate (history n _) ht)).1 ht
    · simpa only [makeStep, dif_neg h] using hn

private theorem seq_rule : Rule seq := by
  classical
  refine ⟨fun r => ?_, fun r n hlo hhi => ?_⟩
  · rw [seq_eq]; simp [makeStep, Nat.log_pow (by decide : 1 < 2)]
  · have hlog : Nat.log 2 n = r := Nat.log_eq_of_pow_le_of_lt_pow hlo.le hhi
    have ht : 0 < seq (n - 2 ^ r) := seq_pos _ (Nat.sub_pos_of_lt hlo)
    have hE := exists_candidate (used seq n) ht
    refine ⟨Nat.find hE, ⟨Nat.find_spec hE, fun _ => Nat.find_min' hE⟩, ?_⟩
    rw [seq_eq]; simp only [makeStep, hlog, dif_pos hlo, dif_pos ht, history_eq]

private theorem gap (n : ℕ) (hn : 0 < n) : ∃ r, 2 ^ r ≤ n ∧ n < 2 ^ (r + 1) :=
  ⟨Nat.log 2 n, Nat.pow_log_le_self 2 hn.ne', Nat.lt_pow_succ_log_self (by decide) n⟩

private theorem rule_pos {a : ℕ → ℕ} (ha : Rule a) (n : ℕ) (hn : 0 < n) : 0 < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨r, hlo, hhi⟩ := gap n hn
    rcases hlo.eq_or_lt with rfl | hlo
    · rw [ha.1]; exact Nat.pow_pos (by decide)
    · obtain ⟨m, hm, h⟩ := ha.2 r n hlo hhi
      have := Nat.pow_pos (a := 2) (n := r) (by decide)
      rw [h]; exact Nat.mul_pos hm.1.1 (ih _ (by omega) (by omega))

private theorem small_candidate (seen : Finset ℕ) {L t : ℕ}
    (hL : 1 < L) (ht : 0 < t) (htl : t < L) (hc : seen.card ≤ L + t - 1)
    (h1 : 1 ∈ seen) (h2 : 2 < L → 2 ∈ seen)
    (htcases : t = 1 ∨ t = 2 ∨ (4 ≤ t ∧ 2 * t ≤ L)) :
    ∃ m < 2 * L, candidate seen t m := by
  by_contra! hNone
  let window := Finset.Ico 1 (2 * L)
  let direct := window.filter (· ∈ seen)
  let shifted := window.filter fun m => m ∉ seen ∧ m * t ∈ seen
  let images := shifted.image (· * t)
  have hcover : window ⊆ direct ∪ shifted := fun m hm => by
    have ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hm
    simp only [direct, shifted, Finset.mem_union, Finset.mem_filter, hm, true_and]
    by_cases hs : m ∈ seen
    · exact .inl hs
    · exact .inr ⟨hs, by_contra fun hf => hNone m hhi ⟨hlo, hs, hf⟩⟩
  have hseen : direct ∪ images ⊆ seen := fun v hv => by
    simp only [direct, images, shifted, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hv
    rcases hv with ⟨_, h⟩ | ⟨_, ⟨_, _, h⟩, rfl⟩ <;> exact h
  have hcharge : 2 * L - 1 ≤ seen.card + (direct ∩ images).card := by
    have h1 : 2 * L - 1 ≤ direct.card + images.card := by
      rw [Finset.card_image_of_injective _ fun _ _ h => Nat.eq_of_mul_eq_mul_right ht h,
        show 2 * L - 1 = window.card by simp [window]]
      exact (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_add_card_inter direct images
    have h3 := Finset.card_le_card hseen
    omega
  have cap (cut : Finset ℕ) (hf : ∀ m ∈ shifted, m * t < 2 * L → m ∈ cut) :
      (direct ∩ images).card ≤ cut.card :=
    (Finset.card_le_card fun v hv => by
      simp only [Finset.mem_inter, direct, window, images, Finset.mem_filter, Finset.mem_Ico,
        Finset.mem_image] at hv
      obtain ⟨⟨⟨_, hlt⟩, _⟩, m, hm, rfl⟩ := hv
      exact Finset.mem_image_of_mem _ (hf m hm hlt)).trans Finset.card_image_le
  rcases htcases with rfl | rfl | ⟨h4, h2t⟩
  · have := cap ∅ fun m hm _ => by simp [shifted] at hm
    rw [Finset.card_empty] at this; omega
  · have := cap (Finset.Ico 3 L) fun m hm hlt => by
      simp only [shifted, window, Finset.mem_filter, Finset.mem_Ico] at hm
      refine Finset.mem_Ico.mpr ⟨?_, by omega⟩
      by_contra; rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
      · exact hm.2.1 h1
      · exact hm.2.1 (h2 (by omega))
    simp at this; omega
  · have := cap (Finset.Icc 1 ((L - 1) / 2)) fun m hm hlt => by
      simp only [shifted, window, Finset.mem_filter, Finset.mem_Ico] at hm
      have := Nat.mul_le_mul_left m h4
      exact Finset.mem_Icc.mpr ⟨hm.1.1, by omega⟩
    simp at this; omega

private theorem power_index {a : ℕ → ℕ} (ha : Rule a) (n : ℕ) (hn : 0 < n)
    (hp : ∃ j, a n = 2 ^ j) : a n = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨r, hlo, hhi⟩ := gap n hn
    rcases hlo.eq_or_lt with rfl | hlo
    · exact ha.1 r
    obtain ⟨m, hm, haN⟩ := ha.2 r n hlo hhi
    let L := 2 ^ r; let k := n - L
    have hLpos : 0 < L := Nat.pow_pos (by decide)
    have htop : n < 2 * L := by simpa [L, pow_succ, Nat.mul_comm] using hhi
    obtain ⟨j, hj⟩ := hp
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨m, by rw [Nat.mul_comm, ← haN, hj]⟩
    have ht : a k = k := ih k (by omega) (by omega) ⟨b, hb⟩
    have hkPow : k = 2 ^ b := ht.symm.trans hb
    obtain ⟨d, _, hd⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨a k, by rw [← haN, hj]⟩
    have hb_lt : b < r :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by rw [← hkPow]; omega)
    have hcases : k = 1 ∨ k = 2 ∨ (4 ≤ k ∧ 2 * k ≤ L) := by
      rcases b with _ | _ | b
      · exact .inl (by simpa using hkPow)
      · exact .inr (.inl (by simpa using hkPow))
      · refine .inr (.inr ⟨?_, ?_⟩)
        · rw [hkPow]; change 2 ^ 2 ≤ _; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        · rw [hkPow, Nat.mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hcard : (used a n).card ≤ L + k - 1 :=
      Finset.card_image_le.trans (by simp; omega)
    obtain ⟨m', hm'lt, hm'⟩ := small_candidate (used a n) (by omega) (by omega) (by omega) hcard
      (mem_used.mpr ⟨1, by decide, by omega, by simpa using ha.1 0⟩)
      (fun _ => mem_used.mpr ⟨2, by decide, by omega, by simpa using ha.1 1⟩) hcases
    have hmlt : m < 2 * L := lt_of_le_of_lt (hm.2 (show candidate (used a n) (a k) m' from by rwa [ht])) hm'lt
    have hdl : d < r + 1 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by simpa [← hd, pow_succ, L, Nat.mul_comm] using hmlt)
    have hmL : m ≤ L := by rw [hd]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact (hm.1.2.1 (mem_used.mpr ⟨m, hm.1.1, by omega, by simpa only [← hd] using ha.1 d⟩)).elim

private theorem rule_inj {a : ℕ → ℕ} (ha : Rule a) : Set.InjOn a (Set.Ici 1) := by
  intro i hi j hj he
  have avoid {u v} (hu : 0 < u) (hlt : u < v) (heq : a u = a v) : False := by
    obtain ⟨r, hlo, hhi⟩ := gap v (by omega)
    rcases hlo.eq_or_lt with rfl | hlo
    · have := power_index ha u hu ⟨r, heq.trans (ha.1 r)⟩
      rw [heq, ha.1 r] at this; omega
    · obtain ⟨m, hm, hv⟩ := ha.2 r v hlo hhi
      exact hm.1.2.2 (mem_used.mpr ⟨u, hu, hlt, heq.trans hv⟩)
  rcases lt_trichotomy i j with h | h | h
  · exact (avoid hi h he).elim
  · exact h
  · exact (avoid hj h he.symm).elim

private theorem rule_surj {a : ℕ → ℕ} (ha : Rule a) : Set.SurjOn a (Set.Ici 1) (Set.Ici 1) := by
  intro x hx
  simp only [Set.mem_image, Set.mem_Ici]
  by_contra! hMiss
  have hfresh (n) : x ∉ used a n := fun h => by
    obtain ⟨i, hi, _, he⟩ := mem_used.mp h; exact hMiss i hi he
  let pos (r : ℕ) := 2 ^ (r + 1) + 1
  have hbound (r) : a (pos r) ≤ x := by
    have h2 : 2 ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_pos r)
    have hhi : pos r < 2 ^ (r + 2) := by rw [pow_succ]; dsimp [pos]; omega
    obtain ⟨m, hm, hv⟩ := ha.2 (r + 1) (pos r) (Nat.lt_succ_self _) hhi
    have hs : pos r - 2 ^ (r + 1) = 1 := Nat.add_sub_cancel_left _ _
    have h1 : a 1 = 1 := by simpa using ha.1 0
    simpa [hs, h1, hv] using hm.2 ⟨hx, hfresh _, by simpa [hs, h1] using hfresh _⟩
  let f (r : ℕ) : Finset.Icc 1 x :=
    ⟨a (pos r), Finset.mem_Icc.mpr ⟨rule_pos ha _ (Nat.succ_pos _), hbound r⟩⟩
  have hinj : Function.Injective f := fun r s h => by
    have he := rule_inj ha (Nat.succ_pos _) (Nat.succ_pos _) (congrArg Subtype.val h)
    have hp : 2 ^ (r + 1) = 2 ^ (s + 1) := by dsimp [pos] at he; omega
    have := Nat.pow_right_injective (by decide : 1 < 2) hp; omega
  have : Finite ℕ := Finite.of_injective f hinj
  exact not_finite ℕ

end A367408

theorem OMA.solution : type_of% @OMA.S_oeis_a367408.main :=
  ⟨⟨A367408.seq, A367408.seq_rule⟩, fun a ha =>
    ⟨fun _ h => A367408.rule_pos ha _ h, A367408.rule_inj ha, A367408.rule_surj ha⟩⟩
