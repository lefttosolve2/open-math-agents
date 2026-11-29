import OMAStatements.S_mse_123994

theorem OMA.solution : type_of% @OMA.S_mse_123994.main := by
  constructor
  · rintro p ⟨k,rfl⟩
    norm_num [pow_add, pow_mul, OMA.S_mse_123994.primitive]
  · intro a
    exact ⟨by ring, ⟨a^2,rfl⟩, ⟨3*a^2,by ring⟩, ⟨8575*a^7,by ring⟩⟩