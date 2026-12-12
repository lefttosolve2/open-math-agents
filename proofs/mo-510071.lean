import OMAStatements.S_mo_510071
import Mathlib

-- Problem: mo-510071
-- Upstream: https://mathoverflow.net/questions/510071
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_510071

variable {H G K M : Type} [Group H] [Group G] [CommRing K] [AddCommGroup M] [Module K M]

def merge {n : ℕ} (i : Fin n) (g : Fin (n+1) → H) (j : Fin n) :=
  if _ : j.val < i.val then g j.castSucc
  else if _ : j.val = i.val then g i.castSucc * g i.succ else g j.succ

def tail {n : ℕ} (g : Fin (n+1) → H) := fun j : Fin n => g j.succ
def init {n : ℕ} (g : Fin (n+1) → H) := fun j : Fin n => g j.castSucc
def ext {n : ℕ} (g : Fin n → H) (x : H) : Fin (n+1) → H :=
  Fin.snoc (α := fun _ => H) g x

def D (a : H → M →ₗ[K] M) (n : ℕ) (c : (Fin n → H) → M) (g : Fin (n+1) → H) :=
  a (g 0) (c (tail g)) + (∑ i : Fin n, (-1 : K) ^ (i.val+1) • c (merge i g)) +
    (-1 : K) ^ (n+1) • c (init g)

variable {p : ℕ}

lemma mid (g : Fin (p+1) → H) (x : H) (i : Fin p) :
    merge i.castSucc (ext g x) = ext (merge i g) x := by
  funext j
  cases j using Fin.lastCases with
  | last =>
    simp [merge, ext, Nat.not_lt_of_ge i.isLt.le, Nat.ne_of_gt i.isLt]
  | cast j =>
    simp [merge, ext, ← Fin.castSucc_succ]

lemma lastM (g : Fin (p+1) → H) (x : H) :
    merge (Fin.last p) (ext g x) = ext (init g) (g (Fin.last p) * x) := by
  funext j
  cases j using Fin.lastCases with
  | last => simp [merge, ext]
  | cast j => simp [merge, ext, init, j.isLt]

lemma expandD (a : H → M →ₗ[K] M) (c : (Fin (p+1) → H) → M)
    (g : Fin (p+1) → H) (x : H) :
    D a (p+1) c (ext g x) =
    a (g 0) (c (ext (tail g) x)) +
    ((∑ i : Fin p, (-1 : K) ^ (i.val+1) • c (ext (merge i g) x)) +
      (-1 : K) ^ (p+1) • c (ext (init g) (g (Fin.last p) * x))) +
    (-1 : K) ^ (p+2) • c g := by
  have ht : tail (ext g x) = ext (tail g) x := by
    funext j
    cases j using Fin.lastCases with
    | last => simp [tail, ext]
    | cast j => simp [tail, ext, ← Fin.castSucc_succ]
  have hi : init (ext g x) = g := by funext j; simp [init, ext]
  have hz : ext g x 0 = g 0 := Fin.snoc_castSucc (α := fun _ => H) x g 0
  unfold D
  rw [ht, hi, hz, Fin.sum_univ_castSucc, lastM]
  simp only [mid, Fin.val_castSucc, Fin.val_last]

lemma finite (m : ℕ) (e : Fin m ≃ H) (u : K) (hu : (m : K) * u = 1)
    (a : H → M →ₗ[K] M) (c : (Fin (p+1) → H) → M)
    (hc : ∀ g, D a (p+1) c g = 0) :
    ∃ b, ∀ g, D a p b g = c g := by
  let : Fintype H := Fintype.ofEquiv _ e
  have card : Fintype.card H = m := by rw [← Fintype.card_congr e, Fintype.card_fin]
  let A := fun t : Fin p → H => ∑ x : H, c (ext t x)
  let s := (-1 : K) ^ (p+1)
  refine ⟨fun t => (s * u) • A t, fun g => ?_⟩
  have h : D a p A g + (m : K) • ((-1 : K) ^ (p+2) • c g) = 0 := by
    have hsum : (∑ x : H, D a (p+1) c (ext g x)) = 0 := by simp [hc]
    have perm : (∑ x : H, c (ext (init g) (g (Fin.last p) * x))) = A (init g) :=
      Equiv.sum_comp (Equiv.mulLeft (g (Fin.last p))) (fun x => c (ext (init g) x))
    simp only [expandD, Finset.sum_add_distrib, ← map_sum, ← Finset.smul_sum,
      perm, Finset.sum_const, Finset.card_univ, card] at hsum
    rw [Finset.sum_comm] at hsum
    simp only [← Finset.smul_sum, ← add_assoc] at hsum
    rw [Nat.cast_smul_eq_nsmul, smul_comm m]
    exact hsum
  have hd : D a p A g = (m : K) • (s • c g) := by
    rw [pow_succ (-1 : K) (p+1), mul_neg_one, neg_smul, smul_neg, ← sub_eq_add_neg] at h
    exact sub_eq_zero.mp h
  have scale : D a p (fun t => (s * u) • A t) g = (s * u) • D a p A g := by
    unfold D
    rw [map_smul, smul_add, smul_add, Finset.smul_sum]
    simp only [smul_comm (s * u)]
  have hs : s * s = 1 := by simp [s, ← mul_pow]
  rw [scale, hd, smul_smul, smul_smul, show s * u * (m : K) * s = 1 by
    calc
      _ = s * s * ((m : K) * u) := by ring
      _ = 1 := by rw [hs, hu, one_mul], one_smul]

lemma pull (π : G → H) (hp : ∀ x y, π (x*y) = π x * π y)
    (a : H → M →ₗ[K] M) (n : ℕ) (c : (Fin n → H) → M) (g : Fin (n+1) → G) :
    D (fun x => a (π x)) n (fun t => c (fun j => π (t j))) g =
    D a n c (fun j => π (g j)) := by
  have he (i : Fin n) : (fun j => π (merge i g j)) = merge i (fun j => π (g j)) := by
    funext j
    unfold merge
    split_ifs <;> simp [hp]
  unfold D
  simp only [he]
  rfl

end OMA.Aux_mo_510071

open OMA.Aux_mo_510071

theorem OMA.solution : type_of% @OMA.S_mo_510071.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H K M _ _ _ _ m e u hu a _ _ p mg δ c hc
    exact OMA.Aux_mo_510071.finite m e u hu a c hc
  · intro G H K M _ _ _ _ _ m e u hu π hp a _ _ p mg δ c C hf sur hc
    have hc' : ∀ g, D (fun x => a (π x)) (p+1) c g = 0 := hc
    rw [funext hf] at hc'
    have hC : ∀ t, D a (p+1) C t = 0 := by
      intro t
      choose g hg using fun j => sur (t j)
      specialize hc' g
      rw [pull π hp, funext hg] at hc'
      exact hc'
    obtain ⟨B,hB⟩ := OMA.Aux_mo_510071.finite m e u hu a C hC
    refine ⟨fun t => B (fun j => π (t j)), B, fun _ => rfl, fun g => ?_⟩
    exact (pull π hp a p B g).trans ((hB _).trans (hf g).symm)
  · intro E _ d step nextPage iso base
    have vanish : ∀ r p q, 2 ≤ r → 1 ≤ p → ∀ x : E r p q, x = 0 := by
      intro r p q hr hp
      induction r, hr using Nat.le_induction with
      | base => exact base p q hp
      | succ r hr ih => exact nextPage r p q hr ih
    have zeroD : ∀ r p q, 2 ≤ r → ∀ x : E r p q, d r p q x = 0 :=
      fun r p q hr x => vanish r (p+r) _ hr (by omega) (d r p q x)
    refine ⟨vanish, zeroD, ?_⟩
    intro r q hr
    induction r, hr using Nat.le_induction with
    | base => exact ⟨AddMonoidHom.id _, fun _ h => h, fun y => ⟨y,rfl⟩⟩
    | succ r hr ih =>
      obtain ⟨f, inj, sur⟩ := ih
      obtain ⟨i, s⟩ := iso r q hr (zeroD r 0 q hr)
      refine ⟨(step r q hr (zeroD r 0 q hr)).comp f, fun x h => inj x (i _ h), ?_⟩
      intro y
      obtain ⟨z,hz⟩ := s y
      obtain ⟨x,rfl⟩ := sur z
      exact ⟨x,hz⟩
  · intro G H M _ _ _ m hm e π φ F hp hf ha sur tf g
    let : Fintype H := Fintype.ofEquiv _ e
    have card : Fintype.card H = m := by rw [← Fintype.card_congr e, Fintype.card_fin]
    have h (x : H) : F (π g * x) = φ g + F x := by
      obtain ⟨y,rfl⟩ := sur x
      rw [← hp, ← hf, ha, hf y]
    have eq := Equiv.sum_comp (Equiv.mulLeft (π g)) F
    change (∑ x : H, F (π g * x)) = ∑ x : H, F x at eq
    simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card,
      add_eq_right] at eq
    exact tf m _ hm eq
