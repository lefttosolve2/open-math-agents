-- Upstream: statements/mo-294657.lean (declaration OMA.S_mo_294657.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_294657
import Mathlib

open OMA.S_mo_294657

namespace SB294657

lemma tf (V : Type) [AddCommGroup V] [Module ℂ V] (n : ℕ) (hn : 0 < n) (v : V)
    (h : n • v = 0) : v = 0 := by
  have h' : (n : ℂ) • v = 0 := by rw [Nat.cast_smul_eq_nsmul]; exact h
  exact (smul_eq_zero.1 h').resolve_left (by exact_mod_cast hn.ne')

lemma quot_inj {G M : Type} [AddCommGroup G] [AddCommGroup M] (N : AddSubgroup G) (f : G →+ M)
    (hN : ∀ x, x ∈ N ↔ f x = 0) :
    ∃ φ : (G ⧸ N) →+ M, Function.Injective φ ∧ ∀ a : G, φ (a : G ⧸ N) = f a := by
  refine ⟨QuotientAddGroup.lift N f (fun x hx => AddMonoidHom.mem_ker.2 ((hN x).1 hx)), ?_,
    fun a => QuotientAddGroup.lift_mk _ _ a⟩
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [QuotientAddGroup.lift_mk] at hy
  exact (QuotientAddGroup.eq_zero_iff a).2 ((hN a).2 hy)

lemma p2a (A H : Type) [AddCommGroup A] [AddCommGroup H] (c : A →+ H)
    (hx : ∃ (h : H) (n : ℕ), 0 < n ∧ n • h = 0 ∧ h ∉ c.range)
    (V : Type) [AddCommGroup V] [Module ℂ V] (φ : (H ⧸ c.range) →+ V) :
    ¬ Function.Injective φ := by
  obtain ⟨h, n, hn, hnh, hnot⟩ := hx
  intro hφ
  apply hnot
  rw [← QuotientAddGroup.eq_zero_iff]
  apply hφ
  rw [map_zero]
  apply tf V n hn
  rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, hnh, QuotientAddGroup.mk_zero, map_zero]

def h0 : ℤ × (ℤ ⧸ mulTwoHom.range) := (0, QuotientAddGroup.mk 1)

lemma h0_two : (2 : ℕ) • h0 = 0 := by
  rw [two_nsmul]
  ext
  · simp [h0]
  · show (QuotientAddGroup.mk 1 + QuotientAddGroup.mk 1 : ℤ ⧸ mulTwoHom.range) = 0
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff]
    exact ⟨1, show (2 : ℤ) * 1 = 1 + 1 by norm_num⟩

lemma h0_not : h0 ∉ torsionWitnessMap.range := by
  rintro ⟨k, hk⟩
  have h2 := congrArg Prod.snd hk
  change (0 : ℤ ⧸ mulTwoHom.range) = QuotientAddGroup.mk 1 at h2
  obtain ⟨m, hm⟩ := (QuotientAddGroup.eq_zero_iff (1 : ℤ)).1 h2.symm
  change 2 * m = 1 at hm
  omega

def dimR (r : ℕ) (p : Fin (2 * r + 1)) : ℕ := if p.val = 1 ∨ p.val = 2 * r - 1 then 1 else 0

lemma p3a (dim : Fin (2 * 1 + 1) → ℕ) (hsym : ∀ p : Fin (2 * 1 + 1), dim (oppIndex p) = dim p)
    (v : HodgeSpace 1 dim) (hreal : IsRealHodgeClass hsym v) :
    IsHodgeRRClass v ↔ projH02r v = 0 := by
  constructor
  · intro hH
    exact hH _ (by norm_num)
  · intro h0 p hp
    obtain ⟨_ | _ | _ | k, hpl⟩ := p
    · exact h0
    · exact absurd rfl hp
    · funext j
      have h' : v ⟨2, hpl⟩ j =
          starRingEnd ℂ (v ⟨0, by omega⟩ (Fin.cast (hsym ⟨0, by omega⟩) j)) :=
        hreal ⟨0, by omega⟩ (Fin.cast (hsym ⟨0, by omega⟩) j)
      have h2 : v ⟨0, by omega⟩ (Fin.cast (hsym ⟨0, by omega⟩) j) = 0 := congrFun h0 _
      simp only [h', h2, map_zero, Pi.zero_apply]
    · omega

lemma p3b (r : ℕ) (hr : 2 ≤ r) :
    ∃ (dim : Fin (2 * r + 1) → ℕ)
      (hsym : ∀ p : Fin (2 * r + 1), dim (oppIndex p) = dim p)
      (v : HodgeSpace r dim),
      dim ⟨0, Nat.zero_lt_succ (2 * r)⟩ = 0 ∧
      IsRealHodgeClass hsym v ∧
      projH02r v = 0 ∧
      ¬ IsHodgeRRClass v ∧
      projDeligne v ≠ 0 := by
  have hsym : ∀ p : Fin (2 * r + 1), dimR r (oppIndex p) = dimR r p := by
    intro p
    have := p.isLt
    show (if 2 * r - p.val = 1 ∨ 2 * r - p.val = 2 * r - 1 then 1 else 0) =
      (if p.val = 1 ∨ p.val = 2 * r - 1 then 1 else 0)
    split_ifs <;> omega
  have hd0 : dimR r ⟨0, Nat.zero_lt_succ (2 * r)⟩ = 0 := by
    show (if (0 : ℕ) = 1 ∨ (0 : ℕ) = 2 * r - 1 then 1 else 0) = 0
    rw [if_neg (by omega)]
  have hd1 : 0 < dimR r ⟨1, by omega⟩ := by
    show 0 < (if (1 : ℕ) = 1 ∨ (1 : ℕ) = 2 * r - 1 then 1 else 0)
    rw [if_pos (Or.inl rfl)]
    norm_num
  refine ⟨dimR r, hsym, fun _ _ => 1, hd0, fun p j => by simp, ?_, ?_, ?_⟩
  · funext j
    exact absurd (Nat.lt_of_lt_of_eq j.isLt hd0) (Nat.not_lt_zero _)
  · intro h
    have := congrFun (h ⟨1, by omega⟩ (by show 1 ≠ r; omega)) ⟨0, hd1⟩
    exact one_ne_zero this
  · intro h
    have := congrFun (congrFun h ⟨1, by omega⟩) ⟨0, hd1⟩
    exact one_ne_zero this

lemma p4 (r : ℕ) (dim : Fin (2 * r + 1) → ℕ)
    (hsym : ∀ p : Fin (2 * r + 1), dim (oppIndex p) = dim p)
    (H : Type) [AddCommGroup H] (iota : H →+ HodgeSpace r dim)
    (hreal : ∀ h : H, IsRealHodgeClass hsym (iota h)) :
    (∀ h : H, h ∈ hodgeSubgroup iota ↔ projDeligne (iota h) = 0) ∧
    (∃ φ : (H ⧸ hodgeSubgroup iota) →+
        ((p : Fin r) →
          (Fin (dim ⟨p.val, Nat.lt_trans p.isLt
            (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left r (Nat.succ_pos 1)))⟩) → ℂ)),
      Function.Injective φ) := by
  have key : ∀ h : H, h ∈ hodgeSubgroup iota ↔ projDeligne (iota h) = 0 := by
    intro h
    show IsHodgeRRClass (iota h) ↔ _
    constructor
    · intro hH
      funext p
      exact hH _ (ne_of_lt p.isLt)
    · intro hD p hp
      funext j
      rcases lt_or_gt_of_ne hp with hlt | hgt
      · exact congrFun (congrFun hD ⟨p.val, hlt⟩) j
      · have hpl := p.isLt
        have hq : iota h (oppIndex p) = 0 :=
          congrFun hD ⟨(oppIndex p).val, by show 2 * r - p.val < r; omega⟩
        have := hreal h p j
        rw [hq] at this
        exact (map_eq_zero _).1 this.symm
  refine ⟨key, ?_⟩
  let ψ : H →+ ((p : Fin r) →
      (Fin (dim ⟨p.val, Nat.lt_trans p.isLt
        (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left r (Nat.succ_pos 1)))⟩) → ℂ)) :=
    { toFun := fun h => projDeligne (iota h)
      map_zero' := by funext p; simp [projDeligne]
      map_add' := by intro a b; funext p; simp [projDeligne] }
  obtain ⟨φ, hφ, _⟩ := quot_inj (hodgeSubgroup iota) ψ key
  exact ⟨φ, hφ⟩

end SB294657

open SB294657 in
theorem OMA.solution : type_of% @OMA.S_mo_294657.main := by
  refine ⟨fun A H V _ _ _ _ c α hex => ?_, ⟨p2a, ⟨h0, h0_two, h0_not⟩,
    fun V _ _ φ => p2a _ _ torsionWitnessMap ⟨h0, 2, by norm_num, h0_two, h0_not⟩ V φ⟩,
    ⟨p3a, p3b⟩, p4⟩
  obtain ⟨φ, hφ, hmk⟩ := quot_inj c.range α hex
  refine ⟨⟨φ, hφ⟩, fun n hn x hx => ?_, fun n hn h hh => ?_⟩
  · apply hφ
    rw [map_zero]
    apply tf V n hn
    rw [← map_nsmul, hx, map_zero]
  · rw [hex]
    apply tf V n hn
    rw [← map_nsmul, hh, map_zero]
