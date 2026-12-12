import OMAStatements.S_mo_98655
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open OMA.S_mo_98655 Filter Topology
namespace ExactTest
variable {A : Type} [DecidableEq A] {p : A → ℝ} {n : ℕ}

omit [DecidableEq A] in
lemma box (p : A → ℝ) (n : ℕ) (s : Finset A) :
    (∑ x ∈ Fintype.piFinset (fun _ : Fin n => s), mass p x) = (∑ i ∈ s, p i)^n := by
  simpa [mass] using Finset.sum_prod_piFinset s (fun (_ : Fin n) i => p i)

lemma full (hp : ∀ i, 0 < p i) (h : HasSum p 1) (n : ℕ) :
    HasSum (mass (n := n) p) 1 := by
  apply hasSum_of_isLUB_of_nonneg _ (fun x => (Finset.prod_pos fun i _ => hp (x i)).le)
  constructor
  · rintro _ ⟨s,rfl⟩
    let b := s.biUnion (fun x => Finset.univ.image x)
    have sub : s ⊆ Fintype.piFinset (fun _ : Fin n => b) := by
      intro x hx
      exact Fintype.mem_piFinset.mpr fun i => Finset.mem_biUnion.mpr
        ⟨x,hx,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    apply (Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun x _ _ => (Finset.prod_pos fun i _ => hp (x i)).le)).trans
    change (∑ x ∈ Fintype.piFinset (fun _ : Fin n => b), mass p x) ≤ 1
    rw [box]
    have bound := (h.summable.sum_le_tsum b (fun i _ => (hp i).le)).trans_eq h.tsum_eq
    exact pow_le_one₀ (Finset.sum_nonneg fun i _ => (hp i).le) bound
  · intro b hb
    have lim : Tendsto (fun s : Finset A => (∑ i ∈ s, p i)^n) atTop (𝓝 1) := by
      simpa using (show Tendsto (fun s : Finset A => ∑ i ∈ s, p i) atTop (𝓝 1) from h).pow n
    exact le_of_tendsto lim (Eventually.of_forall fun s => hb ⟨_,box p n s⟩)

lemma freq1 (x : Fin n → A) (i : Fin n) : 1 ≤ freq x i := by
  unfold freq
  exact_mod_cast Finset.card_pos.mpr
    (show (Finset.univ.filter (fun j => x j = x i)).Nonempty from ⟨i, by simp⟩)


omit [DecidableEq A] in
lemma mp (hp : ∀ i, 0 < p i) (x : Fin n → A) : 0 < mass p x :=
  Finset.prod_pos fun i _ => hp (x i)

lemma sp (hp : ∀ i, 0 < p i) (x : Fin n → A) : 0 < score p x :=
  div_pos (lt_of_lt_of_le zero_lt_one (Finset.one_le_prod fun i _ => freq1 x i)) (mp hp x)

lemma logs (hp : ∀ i, 0 < p i) (hn : 0 < n) (x : Fin n → A) :
    G p x = 2 * (Real.log (score p x) - n * Real.log n) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have f (i : Fin n) := (zero_lt_one.trans_le (freq1 x i)).ne'
  have prod : 0 < ∏ i, freq x i := zero_lt_one.trans_le (Finset.one_le_prod fun i _ => freq1 x i)
  have lin (i : Fin n) :
      Real.log (freq x i / (n * p (x i))) =
        Real.log (freq x i) - (Real.log n + Real.log (p (x i))) := by
    rw [Real.log_div (f i) (mul_ne_zero hn' (hp _).ne'), Real.log_mul hn' (hp _).ne']
  rw [G, score, Real.log_div prod.ne' (mp hp x).ne', mass, Real.log_prod (fun i _ => f i),
    Real.log_prod (fun i _ => (hp (x i)).ne')]
  simp only [lin, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma capture (hp : ∀ i, 0 < p i) (h : HasSum (mass (n := n) p) 1) (x : Fin n → A)
    (w : Finset (Fin n → A)) (hw : 1 - (∑ y ∈ w, mass p y) ≤ 1 / score p x)
    (y : Fin n → A) (hy : score p y < score p x) : y ∈ w := by
  by_contra hn
  have bound := (h.summable.sum_le_tsum (insert y w) (fun z _ => (mp hp z).le)).trans_eq h.tsum_eq
  rw [Finset.sum_insert hn] at bound
  have heavy : 1 / score p x < mass p y := by
    rw [div_lt_iff₀ (sp hp x), mul_comm]
    exact lt_of_le_of_lt (Finset.one_le_prod fun i _ => freq1 y i)
      ((div_lt_iff₀ (mp hp y)).mp hy)
  linarith

lemma exactTail (h : HasSum (mass (n := n) p) 1) (x : Fin n → A)
    (w : Finset (Fin n → A)) (cap : ∀ y, score p y < score p x → y ∈ w) :
    tail p x = 1 - ∑ y ∈ w, if score p y < score p x then mass p y else 0 := by
  let f (y : Fin n → A) := if score p y < score p x then mass p y else 0
  have hf : HasSum f (∑ y ∈ w, f y) :=
    hasSum_sum_of_ne_finset_zero fun y hy => if_neg (fun t => hy (cap y t))
  have eq : (fun y => mass p y - f y) =
      (fun y => if score p x ≤ score p y then mass p y else 0) := by
    ext y
    rcases lt_or_ge (score p y) (score p x) with ht|ht
    · simp [f,ht,ht.not_ge]
    · simp [f,ht,ht.not_gt]
  have r := (h.sub hf).tsum_eq
  rw [eq] at r
  exact r

lemma valid (hp : ∀ i, 0 < p i) (h : HasSum (mass (n := n) p) 1)
    (α : ℝ) (ha : 0 ≤ α) :
    (∑' x : Fin n → A, if tail p x ≤ α then mass p x else 0) ≤ α := by
  apply Real.tsum_le_of_sum_le
  · intro x
    change 0 ≤ if tail p x ≤ α then mass p x else 0
    split; exacts [(mp hp x).le,le_rfl]
  intro w
  rw [← Finset.sum_filter]
  let b := w.filter (fun x => tail p x ≤ α)
  change (∑ z ∈ b, mass p z) ≤ α
  by_cases hb : b.Nonempty
  · obtain ⟨y,hy,hmin⟩ := b.exists_min_image (score p) hb
    have low := (Finset.mem_filter.mp hy).2
    let g := fun z : Fin n → A => if score p y ≤ score p z then mass p z else 0
    have hg (z) : 0 ≤ g z := by unfold g; split; exacts [(mp hp z).le,le_rfl]
    have sg : Summable g := by
      apply summable_of_sum_le (c := 1) hg
      intro s
      refine le_trans (Finset.sum_le_sum ?_)
        ((h.summable.sum_le_tsum s (fun z _ => (mp hp z).le)).trans_eq h.tsum_eq)
      intro z _
      unfold g
      split; exacts [le_rfl,(mp hp z).le]
    exact le_trans (Finset.sum_le_sum (s := b)
      (fun z hz => le_of_eq (if_pos (hmin z hz)).symm))
      ((sg.sum_le_tsum b (fun z _ => hg z)).trans low)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hb, Finset.sum_empty]
    exact ha
end ExactTest
open ExactTest

theorem OMA.solution : type_of% @OMA.S_mo_98655.main := by
  intro A _ _ p hp h n hn
  have total := full hp h n
  refine ⟨total, fun x => ⟨logs hp hn x, ?_, ?_⟩, valid hp total⟩
  · have lim : Tendsto (fun s : Finset A => (∑ i ∈ s, p i)^n) atTop (𝓝 1) := by
      simpa using (show Tendsto (fun s : Finset A => ∑ i ∈ s, p i) atTop (𝓝 1) from h).pow n
    have lt : 1 - 1 / score p x < 1 := sub_lt_self _ (one_div_pos.mpr (sp hp x))
    obtain ⟨s,hs⟩ := (lim.eventually (lt_mem_nhds lt)).exists
    exact ⟨s,by linarith⟩
  · intro w hw
    have cap := capture hp total x w hw
    exact ⟨cap,exactTail total x w cap⟩


