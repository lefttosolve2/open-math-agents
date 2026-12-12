import OMAStatements.S_mo_510071
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.NatInt

open OMA.S_mo_510071

namespace OMA.P_mo_510071

def merge {H : Type} [Mul H] {n : ℕ} (i : Fin n) (g : Fin (n + 1) → H)
    (j : Fin n) : H :=
  if j.val < i.val then g j.castSucc
  else if j.val = i.val then g i.castSucc * g i.succ
  else g j.succ

def delta {H K M : Type} [Mul H] [CommRing K] [AddCommGroup M] [Module K M]
    (act : H → M →ₗ[K] M) {n : ℕ} (c : (Fin n → H) → M) (g : Fin (n + 1) → H) : M :=
  act (g 0) (c (fun j => g j.succ)) +
    (∑ i : Fin n, (-1 : K) ^ (i.val + 1) • c (merge i g)) +
    (-1 : K) ^ (n + 1) • c (Fin.init g)

lemma reindex {H M : Type} [Group H] [AddCommMonoid M] {m : ℕ}
    (e : Fin m ≃ H) (a : H) (f : H → M) :
    (∑ k, f (a * e k)) = ∑ k, f (e k) := by
  exact Fintype.sum_equiv ((e.trans (Equiv.mulLeft a)).trans e.symm) _ _ (by simp)

lemma tail_snoc {H : Type} {p : ℕ} (g : Fin (p + 1) → H) (t : H) :
    (fun j : Fin (p + 1) => Fin.snoc (α := fun _ => H) g t j.succ) = Fin.snoc (α := fun _ => H) (fun j : Fin p => g j.succ) t := by
  funext j
  cases j using Fin.lastCases with
  | last => simpa only [show (Fin.last p).succ = Fin.last (p + 1) from rfl, Fin.snoc_last]
  | cast i =>
    rw [show i.castSucc.succ = i.succ.castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_castSucc]

lemma inner_snoc {H : Type} [Mul H] {p : ℕ} (i : Fin p) (g : Fin (p + 1) → H) (t : H) :
    merge i.castSucc (Fin.snoc g t) = Fin.snoc (merge i g) t := by
  funext j
  cases j using Fin.lastCases with
  | last =>
    have h := i.isLt
    simp only [merge, Fin.val_last, Fin.val_castSucc, Fin.snoc_last]
    rw [if_neg (by omega), if_neg (by omega)]
    exact Fin.snoc_last (α := fun _ => H) t g
  | cast j =>
    simp only [merge, Fin.snoc_castSucc, Fin.val_castSucc,
      show j.castSucc.succ = j.succ.castSucc from rfl,
      show i.castSucc.succ = i.succ.castSucc from rfl]

lemma last_snoc {H : Type} [Mul H] {p : ℕ} (g : Fin (p + 1) → H) (t : H) :
    merge (Fin.last p) (Fin.snoc g t) = Fin.snoc (Fin.init g) (g (Fin.last p) * t) := by
  funext j
  cases j using Fin.lastCases with
  | last =>
    simp [merge, show (Fin.last p).succ = Fin.last (p + 1) from rfl]
  | cast j =>
    simp [merge, j.isLt, Fin.init]

lemma finite_exact {H K M : Type} [Group H] [CommRing K] [AddCommGroup M] [Module K M]
    {m : ℕ} (e : Fin m ≃ H) (v : K) (hv : (m : K) * v = 1)
    (act : H → M →ₗ[K] M) {p : ℕ} (c : (Fin (p + 1) → H) → M)
    (hc : ∀ g, delta act c g = 0) :
    ∃ b : (Fin p → H) → M, ∀ g, delta act b g = c g := by
  let s : K := (-1) ^ (p + 1)
  let raw (g : Fin p → H) := ∑ k, c (Fin.snoc g (e k))
  refine ⟨fun g => (s * v) • raw g, fun g => ?_⟩
  have h (t : H) := hc (Fin.snoc g t)
  simp only [delta, Fin.sum_univ_castSucc (n := p), Fin.val_castSucc, Fin.val_last,
    inner_snoc, last_snoc, tail_snoc, Fin.snoc_apply_zero, Fin.init_snoc] at h
  have hs : delta act raw g + (-1 : K) ^ (p + 1 + 1) • ((m : K) • c g) = 0 := by
    have hsum := Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m))) (fun k _ => h (e k))
    simp only [Finset.sum_add_distrib, ← map_sum, ← Finset.smul_sum] at hsum
    rw [Finset.sum_comm] at hsum
    simp only [← Finset.smul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K] at hsum
    rw [reindex e (g (Fin.last p)) (fun t => c (Fin.snoc (Fin.init g) t))] at hsum
    simpa only [delta, raw, add_assoc] using hsum
  have hr : delta act raw g = s • ((m : K) • c g) := by
    simpa only [pow_succ' (-1 : K) (p + 1), neg_one_mul, neg_smul, neg_neg, s]
      using eq_neg_of_add_eq_zero_left hs
  have hh : s * s = 1 := by
    dsimp [s]
    rw [← mul_pow]
    simp
  have hscale : delta act (fun z => (s * v) • raw z) g = (s * v) • delta act raw g := by
    simp only [delta, LinearMap.map_smul, smul_add, Finset.smul_sum, smul_smul,
      mul_comm _ (s * v)]
  have hscalar : s * v * (s * (m : K)) = 1 := by
    rw [mul_mul_mul_comm, hh, mul_comm v, hv, one_mul]
  rw [hscale, hr, smul_smul s, smul_smul, hscalar, one_smul]

lemma pull_delta {G H K M : Type} [Mul G] [Mul H] [CommRing K] [AddCommGroup M] [Module K M]
    (π : G → H) (hp : ∀ a b, π (a * b) = π a * π b) (act : H → M →ₗ[K] M)
    {n : ℕ} (c : (Fin n → H) → M) (g : Fin (n + 1) → G) :
    delta (fun x => act (π x)) (fun z => c (fun j => π (z j))) g =
      delta act c (fun j => π (g j)) := by
  have hm (i : Fin n) : (fun j => π (merge i g j)) = merge i (fun j => π (g j)) := by
    funext j
    unfold merge
    split
    · rfl
    · split
      · exact hp _ _
      · rfl
  simp only [delta, hm, Fin.init] <;> rfl

end OMA.P_mo_510071

open OMA.P_mo_510071

theorem OMA.solution : type_of% @OMA.S_mo_510071.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H K M _ _ _ _ m e v hv act _ _ p mergeH coboundaryH c hc
    exact finite_exact e v hv act c hc
  · intro G H K M _ _ _ _ _ m e v hv π hp act _ _ p mergeG coboundaryG c cH hc hsur hz
    have hzH (g : Fin (p + 1 + 1) → H) : delta act cH g = 0 := by
      obtain ⟨z, rfl⟩ : ∃ z : Fin (p + 1 + 1) → G, (fun j => π (z j)) = g :=
        ⟨fun j => (hsur (g j)).choose, funext fun j => (hsur (g j)).choose_spec⟩
      rw [← pull_delta π hp, ← funext hc]
      exact hz z
    obtain ⟨bH, hb⟩ := finite_exact e v hv act cH hzH
    refine ⟨fun z => bH (fun j => π (z j)), bH, fun _ => rfl, fun g => ?_⟩
    change delta (fun x => act (π x)) (fun z => bH (fun j => π (z j))) g = c g
    rw [pull_delta π hp, hb, hc]
  · intro E _ d step hs hi hbase
    have hv (r : ℕ) (hr : 2 ≤ r) (p q : ℕ) (hp : 1 ≤ p) : ∀ x : E r p q, x = 0 :=
      Nat.le_induction (hbase p q hp) (fun r hr ih => hs r p q hr ih) r hr
    have hd (r p q : ℕ) (hr : 2 ≤ r) (x : E r p q) : d r p q x = 0 :=
      hv r hr (p + r) _ (by omega) _
    refine ⟨fun r p q hr hp => hv r hr p q hp, hd, fun r q hr => ?_⟩
    induction r, hr using Nat.le_induction with
    | base => exact ⟨AddMonoidHom.id _, fun _ h => h, fun y => ⟨y, rfl⟩⟩
    | succ r hr ih =>
      obtain ⟨f, hf, hsf⟩ := ih
      let s := step r q hr (hd r 0 q hr)
      obtain ⟨hk, hsk⟩ := hi r q hr (hd r 0 q hr)
      refine ⟨s.comp f, fun x hx => hf x (hk (f x) hx), fun y => ?_⟩
      obtain ⟨z, rfl⟩ := hsk y
      obtain ⟨x, rfl⟩ := hsf z
      exact ⟨x, rfl⟩
  · intro G H M _ _ _ m hm e π φ φH hp hc ha hs ht
    have hadd (a b : H) : φH (a * b) = φH a + φH b := by
      obtain ⟨x, rfl⟩ := hs a
      obtain ⟨y, rfl⟩ := hs b
      rw [← hp, ← hc, ha, hc x, hc y]
    intro g
    rw [hc]
    apply ht m _ hm
    have h := reindex e (π g) φH
    simp only [hadd, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin] at h
    exact add_right_cancel (h.trans (zero_add _).symm)
