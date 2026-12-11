import OMAStatements.S_mo_269021
open OMA.S_mo_269021 in
theorem OMA.solution : type_of% @OMA.S_mo_269021.main :=
  ⟨fun x y => by simp only [rot]; ring, fun k hk => ⟨by simp only [rot, Prod.mk.injEq]; constructor <;> ring, by ring,
    fun h => by have := congrArg Prod.snd h; simp at this; omega⟩⟩
