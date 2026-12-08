import OMAStatements.S_mo_243917

open OMA.S_mo_243917
namespace FusionAux
variable {r : ℕ} {u : Fin r} {a : Fin r → Fin r} {N : Fin r → Fin r → Fin r → ℕ} {d : Fin r → ℕ}

lemma length_le (F : IsFusionTable u a N) (B : ∀ i j k, N i j k ≤ 1) (i j : Fin r) : (∑ k, N i j k) ≤ ∑ k, N (a i) i k := by
  calc
    (∑ k, N i j k) = ∑ k, N i j k * N (a i) k j := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← (F.2.2.2.2 i j k).1]
      have h := B i j k
      interval_cases N i j k <;> decide
    _ = ∑ s, N (a i) i s * N s j j := (F.2.2.2.1 (a i) i j j).symm
    _ ≤ _ := Finset.sum_le_sum fun s _ => by simpa using Nat.mul_le_mul_left (N (a i) i s) (B s j j)

lemma min_length (F : IsFusionTable u a N) (B : ∀ i j k, N i j k ≤ 1) (D : IsIntegralFPDimension u a N d) (i : Fin r) (hmin : ∀ k, k ≠ u → d i ≤ d k) : (∑ k, N (a i) i k) ≤ d i := by
  classical
  let T := (Finset.univ : Finset (Fin r)).erase u
  let f := N (a i) i
  have hu : f u = 1 := by
    have h := (F.2.2.1 (a i) i).2 (F.2.1 i).symm
    have hb := B (a i) i u
    dsimp [f]
    omega
  have total := D.2.2.2 (a i) i
  rw [D.2.2.1] at total
  change d i * d i = ∑ k, f k * d k at total
  have hsplit := Finset.sum_erase_add (s := Finset.univ) (fun k => f k * d k) (Finset.mem_univ u)
  change (∑ k ∈ T, f k * d k) + f u * d u = _ at hsplit
  rw [hu, D.2.1, one_mul, ← total] at hsplit
  have hb : (∑ k ∈ T, f k) * d i ≤ ∑ k ∈ T, f k * d k := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    exact Nat.mul_le_mul_left _ (hmin k (Finset.mem_erase.mp hk).1)
  have hl : (∑ k ∈ T, f k) < d i := by
    by_contra! hh
    have := Nat.mul_le_mul_right (d i) hh
    omega
  have hsplit' := Finset.sum_erase_add (s := Finset.univ) f (Finset.mem_univ u)
  change (∑ k ∈ T, f k) + f u = ∑ k, f k at hsplit'
  change (∑ k, f k) ≤ d i
  omega

lemma min_maps_max (F : IsFusionTable u a N) (B : ∀ i j k, N i j k ≤ 1) (D : IsIntegralFPDimension u a N d) {i j k : Fin r} (hm : ∀ t, t ≠ u → d i ≤ d t) (hM : ∀ t, d t ≤ d j) (hk : 0 < N i j k) : d k = d j := by
  have hl := (length_le F B i j).trans (min_length F B D i hm)
  by_contra hn
  have hlt : d k < d j := lt_of_le_of_ne (hM k) hn
  have hs : (∑ t, N i j t * d t) < ∑ t, N i j t * d j := by
    apply Finset.sum_lt_sum (fun t _ => Nat.mul_le_mul_left _ (hM t))
    exact ⟨k, Finset.mem_univ _, Nat.mul_lt_mul_of_pos_left hlt hk⟩
  rw [← Finset.sum_mul, ← D.2.2.2] at hs
  exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right (d j) hl)) hs

lemma dual_product (F : IsFusionTable u a N) (i j k : Fin r) : N (a j) (a i) (a k) = N i j k := by
  calc
    _ = N j (a k) (a i) := by simpa only [F.2.1 j] using (F.2.2.2.2 (a j) (a i) (a k)).1
    _ = N (a i) k j := by simpa only [F.2.1 k] using (F.2.2.2.2 j (a k) (a i)).2
    _ = _ := (F.2.2.2.2 i j k).1.symm

def Keeps (N : Fin r → Fin r → Fin r → ℕ) (T : Set (Fin r)) (i : Fin r) := ∀ j ∈ T, ∀ k, 0 < N i j k → k ∈ T

lemma keeps_mul (F : IsFusionTable u a N) {T : Set (Fin r)} {i j k : Fin r} (hi : Keeps N T i) (hj : Keeps N T j) (hk : 0 < N i j k) : Keeps N T k := by
  intro x hx y hy
  have h : 0 < ∑ s, N i j s * N s x y := lt_of_lt_of_le (Nat.mul_pos hk hy) (Finset.single_le_sum (fun t _ => Nat.zero_le (N i j t * N t x y)) (Finset.mem_univ k))
  rw [F.2.2.2.1] at h
  obtain ⟨s, _, hs⟩ := (Finset.sum_pos_iff_of_nonneg (fun t _ => Nat.zero_le (N j x t * N i t y))).mp h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hs.ne'
  exact hi s (hj x hx s (Nat.pos_of_ne_zero h₁)) y (Nat.pos_of_ne_zero h₂)

lemma allOne (F : IsFusionTable u a N) (S : IsSimpleFusionTable u a N) (B : ∀ i j k, N i j k ≤ 1) (D : IsIntegralFPDimension u a N d) (z : Fin r) : d z = 1 := by
  classical
  by_contra hz
  have nz : z ≠ u := fun e => hz (e ▸ D.2.1)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ.erase u) d ⟨z, Finset.mem_erase.mpr ⟨nz, Finset.mem_univ _⟩⟩
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ d ⟨u, Finset.mem_univ _⟩
  let T : Set (Fin r) := {x | d x = d w}
  let A : Set (Fin r) := {x | Keeps N T x ∧ Keeps N T (a x)}
  have hu : Keeps N T u := by
    intro x hx y hy
    rw [(F.1 x y).1] at hy
    split at hy <;> simp_all
  have au : a u = u := by
    symm
    apply (F.2.2.1 u u).mp
    simp [(F.1 u u).1]
  have hclose : ∀ x y k, x ∈ A → y ∈ A → 0 < N x y k → k ∈ A := by
    intro x y k hx hy h
    exact ⟨keeps_mul F hx.1 hy.1 h, keeps_mul F hy.2 hx.2 (by rwa [dual_product F])⟩
  have hd : ∀ x, x ∈ A → a x ∈ A := by
    intro x hx
    exact ⟨hx.2, by simpa only [F.2.1 x] using hx.1⟩
  have hm : ∀ v, d v = d i → Keeps N T v := by
    intro v hv j hj k hk
    change d j = d w at hj
    change d k = d w
    apply Eq.trans _ hj
    apply min_maps_max F B D _ _ hk
    · intro t ht
      rw [hv]
      exact hmin t (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩)
    · intro t
      rw [hj]
      exact hw t (Finset.mem_univ _)
  have hiA : i ∈ A := ⟨hm _ rfl, hm _ (D.2.2.1 _)⟩
  rcases S.2 A ⟨hu, by rwa [au]⟩ hd hclose with h | h
  · rw [h] at hiA
    exact (Finset.mem_erase.mp hi).1 hiA
  · have ha : a w ∈ A := h ▸ Set.mem_univ _
    have huT : u ∈ T := ha.1 w rfl u ((F.2.2.1 (a w) w).2 (F.2.1 w).symm)
    change d u = d w at huT
    have := hw z (Finset.mem_univ _)
    have := D.1 z
    have := D.2.1
    omega

lemma unique_prod (D : IsIntegralFPDimension u a N d) (H : ∀ x, d x = 1) (i j : Fin r) : ∃ t, ∀ k, N i j k = if t = k then 1 else 0 := by
  classical
  have hs : (∑ k, N i j k) = 1 := by simpa [H] using (D.2.2.2 i j).symm
  have hp : 0 < ∑ k, N i j k := by omega
  obtain ⟨t, _, ht⟩ := (Finset.sum_pos_iff_of_nonneg (fun k _ => Nat.zero_le (N i j k))).mp hp
  have her := Finset.sum_erase_add (s := Finset.univ) (N i j) (Finset.mem_univ t)
  refine ⟨t, fun k => ?_⟩
  split
  · rename_i h
    subst k
    omega
  · rename_i h
    have hle := Finset.single_le_sum (fun k _ => Nat.zero_le (N i j k)) (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩)
    omega

lemma prime_equiv {G : Type} [AddGroup G] [Fintype G] (hc : 1 < Fintype.card G) (hs : ∀ H : AddSubgroup G, (H : Set G) = {0} ∨ (H : Set G) = Set.univ) : ∃ p : ℕ, Nat.Prime p ∧ ∃ e : G ≃ ZMod p, e 0 = 0 ∧ (∀ i, e (-i) = -(e i)) ∧ (∀ i j, e (i+j) = e i + e j) := by
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hc)
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card (G := G) p hdvd
  have hfull : ∀ x, x ∈ AddSubgroup.zmultiples g := by
    rcases hs (AddSubgroup.zmultiples g) with h | h
    · have hm : g ∈ (AddSubgroup.zmultiples g : Set G) := AddSubgroup.mem_zmultiples g
      rw [h] at hm
      have e : g = 0 := hm
      rw [e, addOrderOf_zero] at hg
      exact (hp.ne_one hg.symm).elim
    · exact Set.eq_univ_iff_forall.mp h
  have hcard : Nat.card G = p := by
    calc
      _ = Nat.card (AddSubgroup.zmultiples g) := (Nat.card_congr (Equiv.subtypeUnivEquiv hfull)).symm
      _ = addOrderOf g := Nat.card_zmultiples _
      _ = _ := hg
  let e := (zmodAddEquivOfGenerator hfull hcard).symm
  exact ⟨p,hp,e.toEquiv,e.map_zero,e.map_neg,e.map_add⟩

lemma pointed (F : IsFusionTable u a N) (S : IsSimpleFusionTable u a N) (D : IsIntegralFPDimension u a N d) (H : ∀ x, d x = 1) : IsPrimeCyclicTable u a N := by
  classical
  choose m hm using unique_prod D H
  have iffpos (i j k) : 0 < N i j k ↔ m i j = k := by by_cases h : m i j = k <;> simp [hm, h]
  have hl (i) : m u i = i := (iffpos _ _ _).mp (by simp [(F.1 i i).1])
  have hi (i) : m (a i) i = u := (iffpos _ _ _).mp ((F.2.2.1 _ _).2 (F.2.1 i).symm)
  have conv (i j) (f : Fin r → ℕ) : (∑ k, N i j k * f k) = f (m i j) := by simp [hm, ite_mul]
  have hassoc (i j k) : m (m i j) k = m i (m j k) := by
    let t := m i (m j k)
    apply (iffpos _ _ _).mp
    have hh := F.2.2.2.1 i j k t
    rw [conv i j (fun s => N s k t), conv j k (fun s => N i s t)] at hh
    rw [hh]
    exact (iffpos _ _ _).mpr rfl
  let _ : AddGroup (Fin r) := @AddGroup.ofLeftAxioms (Fin r) ⟨m⟩ ⟨a⟩ ⟨u⟩ hassoc hl hi
  have hs (K : AddSubgroup (Fin r)) : (K : Set (Fin r)) = {0} ∨ (K : Set (Fin r)) = Set.univ := by
    apply S.2
    · exact K.zero_mem
    · exact fun i hi => K.neg_mem hi
    · intro i j k hi hj hk
      rw [← (iffpos _ _ _).mp hk]
      exact K.add_mem hi hj
  obtain ⟨p,hp,e,h0,hn,ha⟩ := prime_equiv (G := Fin r) (by simpa using S.1) hs
  change ∀ i j, e (m i j) = e i + e j at ha
  refine ⟨p,hp,e,h0,hn,fun i j k => ?_⟩
  simp only [hm, ← ha, e.injective.eq_iff]

end FusionAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243917.main) := by
  rintro ⟨r,u,a,N,d,F,S,B,D,_,h⟩
  exact h (FusionAux.pointed F S D (FusionAux.allOne F S B D))