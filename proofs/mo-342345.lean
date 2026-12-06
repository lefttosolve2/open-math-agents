import OMAStatements.S_mo_342345

open OMA.S_mo_342345

namespace OMA.RAAGEdge

private noncomputable def coordinate {V : Type} (L : SimpleGraph V)
    (c : V) (d : ℕ) : GraphGroup L →* Multiplicative (ZMod d) := by
  classical
  exact PresentedGroup.toGroup (f := fun v =>
    Multiplicative.ofAdd (if v = c then 1 else 0 : ZMod d)) (by
      rintro r ⟨v, w, _, rfl⟩
      simp [mul_assoc])

private theorem coordinateVertex {V : Type} (L : SimpleGraph V) (c : V) (d : ℕ) :
    coordinate L c d (vertex L c) = Multiplicative.ofAdd (1 : ZMod d) := by
  classical
  simp [coordinate, vertex]

end OMA.RAAGEdge

open OMA.RAAGEdge

theorem OMA.solution : type_of% @OMA.S_mo_342345.main := by
  intro V L c n m hn hm g M s hs
  let _ : NeZero (n * m) := ⟨Nat.ne_of_gt (Nat.mul_pos hn (by omega))⟩
  let f := (coordinate L c (n * m)).comp M.subtype
  refine ⟨f.ker, inferInstance, inferInstance, ?_⟩
  have hf : f s = Multiplicative.ofAdd (n : ZMod (n * m)) := by
    change coordinate L c (n * m) (s : GraphGroup L) = _
    rw [hs, map_mul, map_mul, map_inv, map_pow, coordinateVertex]
    simp [mul_assoc, mul_comm]
    change n • (1 : ZMod (n * m)) = (n : ZMod (n * m))
    simp [nsmul_eq_mul]
  intro j
  rw [MonoidHom.mem_ker, map_zpow, hf]
  change (j • (n : ZMod (n * m))) = 0 ↔ _
  rw [zsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have hz : (j - (m : ℤ) * a) * (n : ℤ) = 0 := by linear_combination ha
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by exact_mod_cast hn.ne'))
  · rintro ⟨a, rfl⟩
    exact ⟨a, by ring⟩
