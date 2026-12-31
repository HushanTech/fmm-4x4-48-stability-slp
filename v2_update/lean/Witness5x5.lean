import Init
namespace R11
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
structure Mat where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
  c8 : Int
  c9 : Int
  c10 : Int
  c11 : Int
  c12 : Int
  c13 : Int
  c14 : Int
  c15 : Int
  c16 : Int
  c17 : Int
  c18 : Int
  c19 : Int
  c20 : Int
  c21 : Int
  c22 : Int
  c23 : Int
  c24 : Int

def circuit (a b : Nat → Int) : Mat :=
  let x50 := a 9 + a 18
  let x51 := a 3 + a 12
  let x52 := a 6 + a 16
  let x53 := a 13 - a 14
  let x54 := a 9 + a 19
  let x55 := a 16 + a 21
  let x56 := a 1 - x51
  let x57 := a 21 - a 22
  let x58 := a 12 - a 2
  let x59 := a 0 + x58
  let x60 := a 23 - a 24
  let x61 := a 8 - a 9
  let x62 := a 9 - a 24
  let x63 := a 0 - a 2
  let x64 := a 22 + x58
  let x65 := a 19 - a 18
  let x66 := a 10 + a 20
  let x67 := a 12 + a 13
  let x68 := a 11 + x55
  let x69 := a 1 - a 3
  let x70 := x60 - x61
  let x71 := x56 - a 22
  let x72 := a 17 + a 18
  let x73 := a 17 + x64
  let x74 := x71 - a 1
  let x75 := x53 + x70
  let x76 := a 0 + x73
  let x77 := x72 - a 15
  let x78 := x57 - a 23
  let x79 := a 21 + x77
  let x80 := x77 - a 16
  let x81 := x61 - x52
  let x82 := a 7 - x64
  let x83 := x67 - a 11
  let x84 := a 9 + x82
  let x85 := a 3 - x75
  let x86 := a 0 + x64
  let x87 := a 11 + x79
  let x88 := x50 + x60
  let x89 := a 20 + x78
  let x90 := a 15 + x87
  let x91 := x84 - a 24
  let x92 := a 20 + x83
  let x93 := x83 - a 10
  let x94 := a 1 - x68
  let x95 := x52 + x70
  let x96 := x93 - x89
  let x97 := x66 - a 5
  let x98 := a 14 - x91
  let x99 := x85 - a 4
  let x100 := a 11 - x90
  let x101 := a 15 + x66
  let x102 := x52 + x75
  let x103 := x99 - x52
  let x104 := a 17 - x71
  let x105 := x85 - a 14
  let x106 := x81 - x65
  let x107 := a 19 + x84
  let x108 := x94 - x103
  let x109 := a 24 - x105
  let x110 := a 4 - x108
  let x111 := x73 + x107
  let x112 := x110 - a 14
  let x113 := x112 - a 24
  let x114 := x65 - x111
  let x115 := x113 - a 19
  let x116 := x97 + x111
  let x117 := x76 - x116
  let x118 := x101 - x116
  let x119 := x65 + x118
  let x120 := x54 + x117
  let x121 := x114 - x60
  let x122 := x120 - x62
  let x123 := x120 - a 9
  let x124 := a 14 + x122
  let x125 := x119 - x60
  let x126 := x53 - x125
  let x127 := x121 - x53
  let x128 := x119 - x81
  let x129 := x103 + x128
  let x130 := a 4 - x124
  let x131 := b 10 - b 12
  let x132 := b 22 - b 23
  let x133 := b 22 - b 20
  let x134 := b 2 + b 4
  let x135 := b 4 + b 14
  let x136 := b 7 - b 6
  let x137 := b 0 + x135
  let x138 := b 1 + x136
  let x139 := b 20 + b 24
  let x140 := b 9 - x134
  let x141 := b 10 + x137
  let x142 := b 23 - b 21
  let x143 := x136 - b 16
  let x144 := b 19 + x134
  let x145 := b 16 + b 21
  let x146 := b 21 - x143
  let x147 := b 8 - b 6
  let x148 := b 5 - b 7
  let x149 := b 0 - b 2
  let x150 := b 17 + x143
  let x151 := b 6 + b 16
  let x152 := b 19 + b 24
  let x153 := b 0 + b 4
  let x154 := x136 - b 11
  let x155 := x148 + x154
  let x156 := x147 - x145
  let x157 := b 1 + x135
  let x158 := x151 - b 5
  let x159 := b 9 - x153
  let x160 := b 11 + x157
  let x161 := b 2 + x135
  let x162 := b 11 - x147
  let x163 := b 9 + x151
  let x164 := b 12 + x161
  let x165 := x152 - b 14
  let x166 := b 3 + x135
  let x167 := x151 - b 8
  let x168 := b 19 + x163
  let x169 := b 24 + x144
  let x170 := b 1 + x147
  let x171 := x131 + x148
  let x172 := b 13 + x166
  let x173 := x165 + x166
  let x174 := b 21 + x158
  let x175 := x142 + x150
  let x176 := x170 - b 3
  let x177 := b 15 - x158
  let x178 := x162 - b 13
  let x179 := b 19 + x153
  let x180 := b 18 - x167
  let x181 := b 24 + x179
  let x182 := b 21 + x163
  let x183 := x166 - b 9
  let x184 := b 14 - x183
  let x185 := b 5 + x159
  let x186 := x157 + x165
  let x187 := x173 - b 24
  let x188 := x186 - b 24
  let x189 := x141 + x185
  let x190 := x177 - x150
  let x191 := x142 + x177
  let x192 := x142 + x180
  let x193 := x150 - x180
  let x194 := b 15 + x179
  let x195 := x164 - x189
  let x196 := x178 - x193
  let x197 := x189 - x172
  let x198 := x190 - x196
  let x199 := x190 - x171
  let x200 := x139 + x194
  let x201 := x154 + x196
  let x202 := x141 - x200
  let x203 := x199 - x133
  let x204 := x164 - x202
  let x205 := x160 - x202
  let x206 := b 12 + x201
  let x207 := x139 - x205
  let x208 := x204 - x139
  let x209 := x172 - x202
  let x210 := x206 - x132
  let x211 := x139 - x209
  let x212 := x203 - x210
  let x213 := x133 + x212
  let x214 := x178 + x212
  let x215 := x192 + x214
  let p0 := x91 * x204
  let p1 := x124 * x181
  let p2 := x59 * x161
  let p3 := x86 * x166
  let p4 := x121 * x208
  let p5 := x110 * x174
  let p6 := x122 * x169
  let p7 := x81 * x167
  let p8 := a 2 * x141
  let p9 := x93 * b 1
  let p10 := x54 * x215
  let p11 := x94 * b 9
  let p12 := x67 * x193
  let p13 := x95 * x143
  let p14 := x113 * x156
  let p15 := x119 * x187
  let p16 := x84 * x209
  let p17 := x126 * x179
  let p18 := x56 * x154
  let p19 := x79 * x140
  let p20 := x105 * x175
  let p21 := x117 * x186
  let p22 := x64 * x172
  let p23 := x127 * x194
  let p24 := x69 * x155
  let p25 := x118 * x188
  let p26 := x55 * b 7
  let p27 := x109 * x192
  let p28 := x85 * x191
  let p29 := x76 * x157
  let p30 := x100 * x195
  let p31 := a 12 * x206
  let p32 := a 20 * x176
  let p33 := x54 * x133
  let p34 := x82 * x202
  let p35 := x125 * x144
  let p36 := x112 * x146
  let p37 := x123 * x173
  let p38 := a 0 * x135
  let p39 := x78 * x131
  let p40 := a 4 * x133
  let p41 := x66 * b 3
  let p42 := x88 * x199
  let p43 := x108 * x182
  let p44 := x50 * x213
  let p45 := x103 * x163
  let p46 := x92 * x170
  let p47 := x75 * x177
  let p48 := x104 * b 11
  let p49 := x72 * x197
  let p50 := a 21 * x171
  let p51 := x99 * x168
  let p52 := x90 * x185
  let p53 := a 3 * x198
  let p54 := x96 * x153
  let p55 := a 4 * x132
  let p56 := x80 * b 9
  let p57 := x130 * x152
  let p58 := a 10 * b 2
  let p59 := x62 * x203
  let p60 := a 20 * x149
  let p61 := a 14 * x132
  let p62 := x97 * x135
  let p63 := x102 * x158
  let p64 := x71 * x162
  let p65 := x114 * x211
  let p66 := x120 * x165
  let p67 := x89 * x134
  let p68 := x87 * x159
  let p69 := x99 * x142
  let p70 := x101 * b 1
  let p71 := a 18 * x210
  let p72 := x58 * x164
  let p73 := x98 * x200
  let p74 := x63 * x137
  let p75 := x77 * x184
  let p76 := x70 * x150
  let p77 := x115 * x145
  let p78 := x106 * b 16
  let p79 := a 16 * b 8
  let p80 := x61 * x180
  let p81 := x129 * b 19
  let p82 := x83 * x138
  let p83 := a 9 * x212
  let p84 := x89 * x147
  let p85 := x65 * x132
  let p86 := x52 * x151
  let p87 := x74 * x178
  let p88 := x111 * x207
  let p89 := x68 * b 5
  let p90 := x73 * x160
  let p91 := x51 * x196
  let p92 := x107 * x205
  let x309 := p5 - p24
  let x310 := p13 - p26
  let x311 := p63 + x309
  let x312 := x311 + p89
  let x313 := p16 + p22
  let x314 := p37 + p41
  let x315 := x314 - p3
  let x316 := p65 - x313
  let x317 := x315 - p15
  let x318 := x310 - p36
  let x319 := p75 + x317
  let x320 := p62 - p66
  let x321 := x320 + p86
  let x322 := p47 + x312
  let x323 := p11 + p38
  let x324 := p18 + x318
  let x325 := p49 + x316
  let x326 := p68 - x319
  let x327 := p82 + x324
  let x328 := p28 + x322
  let x329 := x319 - p19
  let x330 := p34 + x321
  let x331 := p21 - p29
  let x332 := x328 - p53
  let x333 := p43 - x323
  let x334 := x333 + p45
  let x335 := p7 - p79
  let x336 := p35 + x329
  let x337 := p92 + p90
  let x338 := p30 - x325
  let x339 := x319 - p56
  let x340 := x331 - p25
  let x341 := x340 + p70
  let x342 := p14 - p64
  let x343 := x342 + x335
  let x344 := p52 - x325
  let x345 := x338 - p4
  let x346 := p17 + x326
  let x347 := p48 + x312
  let x348 := p44 - p83
  let x349 := x332 - p91
  let x350 := p46 - x327
  let x351 := x350 + x343
  let x352 := p88 + x337
  let x353 := x352 + x341
  let x354 := x351 - p84
  let x355 := p6 - p2
  let x356 := x336 - x355
  let x357 := x356 - p58
  let x358 := p20 + p76
  let x359 := x349 - x358
  let x360 := x344 - p23
  let x361 := p0 + p72
  let x362 := x361 - x345
  let x363 := x357 - x362
  let x364 := p81 + x339
  let x365 := p1 + x346
  let x366 := x365 - p74
  let x367 := x334 - p69
  let x368 := p87 + x332
  let x369 := p39 - p60
  let x370 := x363 - x369
  let x371 := p33 + x353
  let x372 := x312 - p9
  let x373 := x372 + x327
  let x374 := p71 - p50
  let x375 := x374 + x348
  let x376 := p67 - x357
  let x377 := x366 - p54
  let x378 := p77 - x347
  let x379 := x378 + x354
  let x380 := x379 + x373
  let x381 := p32 - p12
  let x382 := x381 - x351
  let x383 := x382 + x359
  let x384 := p55 + x367
  let x385 := x375 - p42
  let x386 := p31 + x324
  let x387 := p27 + p80
  let x388 := x387 + x368
  let x389 := x388 - x383
  let x390 := p59 + x363
  let x391 := x390 + x385
  let x392 := x339 - x341
  let x393 := x316 - p85
  let x394 := x393 - x317
  let x395 := x394 + p79
  let x396 := x395 - x348
  let x397 := x396 + x371
  let x398 := p26 - x329
  let x399 := x398 - x338
  let x400 := x399 + x371
  let x401 := x400 - x375
  let x402 := p78 + p70
  let x403 := x402 - x380
  let x404 := p89 + x326
  let x405 := x404 - x344
  let x406 := x405 + x353
  let x407 := x377 - x376
  let x408 := p41 + x343
  let x409 := x408 + x383
  let x410 := p61 + p58
  let x411 := x410 + x359
  let x412 := x411 + x386
  let x413 := p73 + p8
  let x414 := x413 + x360
  let x415 := x414 - x366
  let x416 := x415 - x370
  let x417 := p51 - x321
  let x418 := x417 - p45
  let x419 := x418 - x364
  let x420 := x313 + x315
  let x421 := x420 + x335
  let x422 := x421 - p83
  let x423 := x422 + x330
  let x424 := x423 + p80
  let x425 := x310 - p76
  let x426 := x425 + x336
  let x427 := x426 + x345
  let x428 := x427 + x330
  let x429 := x428 + x385
  let x430 := x331 - p10
  let x431 := x430 + x337
  let x432 := x431 + x330
  let x433 := x432 + x380
  let x434 := x309 - x322
  let x435 := x434 - x346
  let x436 := x435 + x330
  let x437 := x436 + x360
  let x438 := p57 + x323
  let x439 := x438 + x364
  let x440 := x439 + x377
  let x441 := p3 - p22
  let x442 := x441 - p64
  let x443 := x442 + x367
  let x444 := x443 + x368
  let x445 := p2 - x318
  let x446 := x445 - p72
  let x447 := x446 + x349
  let x448 := x447 + x384
  let x449 := x448 + x386
  let x450 := p29 - p90
  let x451 := x450 + x334
  let x452 := x451 + x347
  let x453 := p24 - p40
  let x454 := x453 + x328
  let x455 := x454 + p8
  let x456 := x455 + p74
  let x457 := x456 + x384
  ⟨x457, x452, x449, x444, x440, x437, x433, x429, x424, x419, x416, x373, x412, x409, x407, x406, x403, x401, x397, x392, x370, x354, x391, x389, x376⟩

def product (a b : Nat → Int) : Mat :=
  ⟨a 0 * b 0 + a 1 * b 5 + a 2 * b 10 + a 3 * b 15 + a 4 * b 20,
   a 0 * b 1 + a 1 * b 6 + a 2 * b 11 + a 3 * b 16 + a 4 * b 21,
   a 0 * b 2 + a 1 * b 7 + a 2 * b 12 + a 3 * b 17 + a 4 * b 22,
   a 0 * b 3 + a 1 * b 8 + a 2 * b 13 + a 3 * b 18 + a 4 * b 23,
   a 0 * b 4 + a 1 * b 9 + a 2 * b 14 + a 3 * b 19 + a 4 * b 24,
   a 5 * b 0 + a 6 * b 5 + a 7 * b 10 + a 8 * b 15 + a 9 * b 20,
   a 5 * b 1 + a 6 * b 6 + a 7 * b 11 + a 8 * b 16 + a 9 * b 21,
   a 5 * b 2 + a 6 * b 7 + a 7 * b 12 + a 8 * b 17 + a 9 * b 22,
   a 5 * b 3 + a 6 * b 8 + a 7 * b 13 + a 8 * b 18 + a 9 * b 23,
   a 5 * b 4 + a 6 * b 9 + a 7 * b 14 + a 8 * b 19 + a 9 * b 24,
   a 10 * b 0 + a 11 * b 5 + a 12 * b 10 + a 13 * b 15 + a 14 * b 20,
   a 10 * b 1 + a 11 * b 6 + a 12 * b 11 + a 13 * b 16 + a 14 * b 21,
   a 10 * b 2 + a 11 * b 7 + a 12 * b 12 + a 13 * b 17 + a 14 * b 22,
   a 10 * b 3 + a 11 * b 8 + a 12 * b 13 + a 13 * b 18 + a 14 * b 23,
   a 10 * b 4 + a 11 * b 9 + a 12 * b 14 + a 13 * b 19 + a 14 * b 24,
   a 15 * b 0 + a 16 * b 5 + a 17 * b 10 + a 18 * b 15 + a 19 * b 20,
   a 15 * b 1 + a 16 * b 6 + a 17 * b 11 + a 18 * b 16 + a 19 * b 21,
   a 15 * b 2 + a 16 * b 7 + a 17 * b 12 + a 18 * b 17 + a 19 * b 22,
   a 15 * b 3 + a 16 * b 8 + a 17 * b 13 + a 18 * b 18 + a 19 * b 23,
   a 15 * b 4 + a 16 * b 9 + a 17 * b 14 + a 18 * b 19 + a 19 * b 24,
   a 20 * b 0 + a 21 * b 5 + a 22 * b 10 + a 23 * b 15 + a 24 * b 20,
   a 20 * b 1 + a 21 * b 6 + a 22 * b 11 + a 23 * b 16 + a 24 * b 21,
   a 20 * b 2 + a 21 * b 7 + a 22 * b 12 + a 23 * b 17 + a 24 * b 22,
   a 20 * b 3 + a 21 * b 8 + a 22 * b 13 + a 23 * b 18 + a 24 * b 23,
   a 20 * b 4 + a 21 * b 9 + a 22 * b 14 + a 23 * b 19 + a 24 * b 24⟩

theorem entry0 (a b : Nat → Int) : (circuit a b).c0 = (product a b).c0 := by
  unfold circuit product
  dsimp only
  grind

theorem entry1 (a b : Nat → Int) : (circuit a b).c1 = (product a b).c1 := by
  unfold circuit product
  dsimp only
  grind

theorem entry2 (a b : Nat → Int) : (circuit a b).c2 = (product a b).c2 := by
  unfold circuit product
  dsimp only
  grind

theorem entry3 (a b : Nat → Int) : (circuit a b).c3 = (product a b).c3 := by
  unfold circuit product
  dsimp only
  grind

theorem entry4 (a b : Nat → Int) : (circuit a b).c4 = (product a b).c4 := by
  unfold circuit product
  dsimp only
  grind

theorem entry5 (a b : Nat → Int) : (circuit a b).c5 = (product a b).c5 := by
  unfold circuit product
  dsimp only
  grind

theorem entry6 (a b : Nat → Int) : (circuit a b).c6 = (product a b).c6 := by
  unfold circuit product
  dsimp only
  grind

theorem entry7 (a b : Nat → Int) : (circuit a b).c7 = (product a b).c7 := by
  unfold circuit product
  dsimp only
  grind

theorem entry8 (a b : Nat → Int) : (circuit a b).c8 = (product a b).c8 := by
  unfold circuit product
  dsimp only
  grind

theorem entry9 (a b : Nat → Int) : (circuit a b).c9 = (product a b).c9 := by
  unfold circuit product
  dsimp only
  grind

theorem entry10 (a b : Nat → Int) : (circuit a b).c10 = (product a b).c10 := by
  unfold circuit product
  dsimp only
  grind

theorem entry11 (a b : Nat → Int) : (circuit a b).c11 = (product a b).c11 := by
  unfold circuit product
  dsimp only
  grind

theorem entry12 (a b : Nat → Int) : (circuit a b).c12 = (product a b).c12 := by
  unfold circuit product
  dsimp only
  grind

theorem entry13 (a b : Nat → Int) : (circuit a b).c13 = (product a b).c13 := by
  unfold circuit product
  dsimp only
  grind

theorem entry14 (a b : Nat → Int) : (circuit a b).c14 = (product a b).c14 := by
  unfold circuit product
  dsimp only
  grind

theorem entry15 (a b : Nat → Int) : (circuit a b).c15 = (product a b).c15 := by
  unfold circuit product
  dsimp only
  grind

theorem entry16 (a b : Nat → Int) : (circuit a b).c16 = (product a b).c16 := by
  unfold circuit product
  dsimp only
  grind

theorem entry17 (a b : Nat → Int) : (circuit a b).c17 = (product a b).c17 := by
  unfold circuit product
  dsimp only
  grind

theorem entry18 (a b : Nat → Int) : (circuit a b).c18 = (product a b).c18 := by
  unfold circuit product
  dsimp only
  grind

theorem entry19 (a b : Nat → Int) : (circuit a b).c19 = (product a b).c19 := by
  unfold circuit product
  dsimp only
  grind

theorem entry20 (a b : Nat → Int) : (circuit a b).c20 = (product a b).c20 := by
  unfold circuit product
  dsimp only
  grind

theorem entry21 (a b : Nat → Int) : (circuit a b).c21 = (product a b).c21 := by
  unfold circuit product
  dsimp only
  grind

theorem entry22 (a b : Nat → Int) : (circuit a b).c22 = (product a b).c22 := by
  unfold circuit product
  dsimp only
  grind

theorem entry23 (a b : Nat → Int) : (circuit a b).c23 = (product a b).c23 := by
  unfold circuit product
  dsimp only
  grind

theorem entry24 (a b : Nat → Int) : (circuit a b).c24 = (product a b).c24 := by
  unfold circuit product
  dsimp only
  grind

theorem congrArg25 (x y : Mat)
    (h0 : x.c0 = y.c0)
    (h1 : x.c1 = y.c1)
    (h2 : x.c2 = y.c2)
    (h3 : x.c3 = y.c3)
    (h4 : x.c4 = y.c4)
    (h5 : x.c5 = y.c5)
    (h6 : x.c6 = y.c6)
    (h7 : x.c7 = y.c7)
    (h8 : x.c8 = y.c8)
    (h9 : x.c9 = y.c9)
    (h10 : x.c10 = y.c10)
    (h11 : x.c11 = y.c11)
    (h12 : x.c12 = y.c12)
    (h13 : x.c13 = y.c13)
    (h14 : x.c14 = y.c14)
    (h15 : x.c15 = y.c15)
    (h16 : x.c16 = y.c16)
    (h17 : x.c17 = y.c17)
    (h18 : x.c18 = y.c18)
    (h19 : x.c19 = y.c19)
    (h20 : x.c20 = y.c20)
    (h21 : x.c21 = y.c21)
    (h22 : x.c22 = y.c22)
    (h23 : x.c23 = y.c23)
    (h24 : x.c24 = y.c24)
    : x = y := by
  cases x
  cases y
  simp_all

theorem correct (a b : Nat → Int) : circuit a b = product a b := by
  exact congrArg25 (circuit a b) (product a b) (entry0 a b) (entry1 a b) (entry2 a b) (entry3 a b) (entry4 a b) (entry5 a b) (entry6 a b) (entry7 a b) (entry8 a b) (entry9 a b) (entry10 a b) (entry11 a b) (entry12 a b) (entry13 a b) (entry14 a b) (entry15 a b) (entry16 a b) (entry17 a b) (entry18 a b) (entry19 a b) (entry20 a b) (entry21 a b) (entry22 a b) (entry23 a b) (entry24 a b)

#print axioms correct
end R11
