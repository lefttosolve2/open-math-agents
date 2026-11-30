import OMAReductions.R_opg_behzads_conjecture_R2_H2_R1

/-!
Proof of `OMA.R_opg_behzads_conjecture_R2_H2_R1.H1`: total coloring of any finite simple graph `G`
with `6 ≤ G.maxDegree` and `Fintype.card V ≤ G.maxDegree + 1`, using the standard odd-order
complete graph total coloring `(2i, i + j)` over `ZMod m` for odd `m ∈ {Δ + 1, Δ + 2}`.
-/

namespace OMA.P_opg_behzads_conjecture_R2_H2_R1_H1

open OMA.S_opg_behzads_conjecture

private lemma proof_H1 : OMA.R_opg_behzads_conjecture_R2_H2_R1.H1 := by
  intro V _ G _ hΔ hcard
  classical
  let Δ := G.maxDegree
  let k := (Δ + 1) / 2
  let m := 2 * k + 1
  have hm1 : Δ + 1 ≤ m := by dsimp [m, k]; omega
  have hm2 : m ≤ Δ + 2 := by dsimp [m, k]; omega
  have hm_pos : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  let e := Fintype.equivFin V
  let φ : V → ZMod m := fun v => ((e v : ℕ) : ZMod m)
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    have hu : (e u : ℕ) < m := lt_of_lt_of_le (e u).isLt (by omega)
    have hv : (e v : ℕ) < m := lt_of_lt_of_le (e v).isLt (by omega)
    have hval := congrArg ZMod.val huv
    dsimp [φ] at hval
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at hval
    exact e.injective (Fin.ext hval)
  have hinv2 : ((k + 1 : ℕ) : ZMod m) * (2 : ZMod m) = 1 := by
    have hmul : (k + 1) * 2 = m + 1 := by dsimp [m]; omega
    calc
      ((k + 1 : ℕ) : ZMod m) * (2 : ZMod m)
          = (((k + 1) * 2 : ℕ) : ZMod m) := by push_cast; rfl
      _ = ((m + 1 : ℕ) : ZMod m) := by rw [hmul]
      _ = (m : ZMod m) + 1 := by push_cast; rfl
      _ = 1 := by rw [ZMod.natCast_self, zero_add]
  let cvZ : V → ZMod m := fun v => (2 : ZMod m) * φ v
  let ceZ : Sym2 V → ZMod m := Sym2.lift ⟨fun a b => φ a + φ b, fun a b => add_comm _ _⟩
  let cv : V → Fin (Δ + 2) := fun v => ⟨(cvZ v).val, lt_of_lt_of_le (ZMod.val_lt _) hm2⟩
  let ce : G.edgeSet → Fin (Δ + 2) := fun z => ⟨(ceZ z.1).val, lt_of_lt_of_le (ZMod.val_lt _) hm2⟩
  refine ⟨cv, ce, ?_, ?_, ?_⟩
  · intro u v huv heq
    have hval : (cvZ u).val = (cvZ v).val := congrArg (Fin.val : Fin (Δ + 2) → ℕ) heq
    have hz : cvZ u = cvZ v := ZMod.val_injective m hval
    have hmul := congrArg (((k + 1 : ℕ) : ZMod m) * ·) hz
    dsimp [cvZ] at hmul
    rw [← mul_assoc, ← mul_assoc, hinv2, one_mul, one_mul] at hmul
    exact G.ne_of_adj huv (hφ_inj hmul)
  · rintro ⟨e1, he1⟩ ⟨e2, he2⟩ hne ⟨v, hv1, hv2⟩ heq
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hv1
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hv2
    have hval : (ceZ s(v, a)).val = (ceZ s(v, b)).val :=
      congrArg (Fin.val : Fin (Δ + 2) → ℕ) heq
    have hz : ceZ s(v, a) = ceZ s(v, b) := ZMod.val_injective m hval
    change φ v + φ a = φ v + φ b at hz
    have hab : a = b := hφ_inj (add_left_cancel hz)
    subst hab
    exact hne rfl
  · rintro ⟨e1, he1⟩ v hv heq
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hv
    have hval : (ceZ s(v, a)).val = (cvZ v).val :=
      congrArg (Fin.val : Fin (Δ + 2) → ℕ) heq
    have hz : ceZ s(v, a) = cvZ v := ZMod.val_injective m hval
    have hsum : φ v + φ a = φ v + φ v := by
      change ceZ s(v, a) = (2 : ZMod m) * φ v at hz
      simpa [ceZ, two_mul] using hz
    have hav : a = v := hφ_inj (add_left_cancel hsum)
    have hadj : G.Adj v a := he1
    exact G.ne_of_adj hadj hav.symm

end OMA.P_opg_behzads_conjecture_R2_H2_R1_H1

theorem OMA.solution : OMA.R_opg_behzads_conjecture_R2_H2_R1.H1 :=
  OMA.P_opg_behzads_conjecture_R2_H2_R1_H1.proof_H1
