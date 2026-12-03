import OMAReductions.R_oeis_a185145_R1

-- Step oeis-a185145.R1.H1: hypothesis H1 of reduction oeis-a185145.R1
-- Credit: @richardhazinski-create

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a185145_R1.H1 := by
  unfold OMA.R_oeis_a185145_R1.H1
  intro n hn h1
  interval_cases n
  · -- n = 1
    refine ⟨4, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 2
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 3
    refine ⟨4, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 4
    refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 5
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 6
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 7
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 8
    refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 9
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 10
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 11
    refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 12
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 13
    refine ⟨150, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 14
    refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 15
    refine ⟨4, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 16
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 17
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 18
    refine ⟨4, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 19
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 20
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 21
    refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 22
    refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 23
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 24
    refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 25
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 26
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 27
    refine ⟨4, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 28
    refine ⟨270, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 29
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 30
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 31
    refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 32
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 33
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 34
    refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 35
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 36
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 37
    refine ⟨180, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 38
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 39
    refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 40
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 41
    refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 42
    refine ⟨150, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 43
    refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 44
    refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 45
    refine ⟨4, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 46
    refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 47
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 48
    refine ⟨4, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 49
    refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 50
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 51
    refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 52
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 53
    refine ⟨150, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 54
    refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 55
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 56
    refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 57
    refine ⟨4, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 58
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 59
    refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 60
    refine ⟨4, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 61
    refine ⟨462, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 62
    refine ⟨180, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 63
    refine ⟨1230, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 64
    refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 65
    refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 66
    refine ⟨108, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 67
    refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 68
    refine ⟨180, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 69
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 70
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 71
    refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 72
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 73
    refine ⟨570, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 74
    refine ⟨102, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 75
    refine ⟨462, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 76
    refine ⟨180, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 77
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 78
    refine ⟨4, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 79
    refine ⟨198, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 80
    refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 81
    refine ⟨522, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 82
    refine ⟨600, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 83
    refine ⟨1050, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 84
    refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 85
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 86
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 87
    refine ⟨4, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 88
    refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 89
    refine ⟨432, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 90
    refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 91
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 92
    refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 93
    refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 94
    refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 95
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 96
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 97
    refine ⟨150, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 98
    refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 99
    refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 100
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 101
    refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 102
    refine ⟨270, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 103
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 104
    refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 105
    refine ⟨4, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 106
    refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 107
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 108
    refine ⟨4, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 109
    refine ⟨102, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 110
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 111
    refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 112
    refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 113
    refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 114
    refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 115
    refine ⟨822, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 116
    refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 117
    refine ⟨180, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 118
    refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 119
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 120
    refine ⟨102, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 121
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 122
    refine ⟨270, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 123
    refine ⟨1950, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 124
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 125
    refine ⟨72, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 126
    refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 127
    refine ⟨180, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 128
    refine ⟨180, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 129
    refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 130
    refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 131
    refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 132
    refine ⟨420, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 133
    refine ⟨1620, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 134
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 135
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 136
    refine ⟨192, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 137
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 138
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 139
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 140
    refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 141
    refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 142
    refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 143
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 144
    refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 145
    refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 146
    refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 147
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 148
    refine ⟨600, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 149
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 150
    refine ⟨4, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 151
    refine ⟨420, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 152
    refine ⟨420, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 153
    refine ⟨180, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 154
    refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 155
    refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 156
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 157
    refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 158
    refine ⟨420, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 159
    refine ⟨180, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 160
    refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 161
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 162
    refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 163
    refine ⟨2310, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 164
    refine ⟨270, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 165
    refine ⟨4, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 166
    refine ⟨180, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 167
    refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 168
    refine ⟨600, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 169
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 170
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 171
    refine ⟨192, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 172
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 173
    refine ⟨240, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 174
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 175
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 176
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 177
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 178
    refine ⟨150, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 179
    refine ⟨192, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 180
    refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 181
    refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 182
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 183
    refine ⟨180, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 184
    refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 185
    refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 186
    refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 187
    refine ⟨420, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 188
    refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 189
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 190
    refine ⟨72, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 191
    refine ⟨600, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 192
    refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 193
    refine ⟨5100, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 194
    refine ⟨2088, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 195
    refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 196
    refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 197
    refine ⟨570, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 198
    refine ⟨600, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 199
    refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- n = 200
    refine ⟨108, ?_, ?_, ?_, ?_⟩ <;> norm_num
