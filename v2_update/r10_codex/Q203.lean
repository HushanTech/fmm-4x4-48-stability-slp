import Init
namespace R10Q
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

/- Each register holds the numerator of its rational value. -/
def numerators (a b : Nat → Int) : Mat :=
  let x32 := a 4 + a 7
  let x33 := a 10 + a 14
  let x34 := a 0 + a 3
  let x35 := x33
  let x36 := x35 - 2 * a 10
  let x37 := x32 + x34
  let x38 := 2 * a 2 + x36
  let x39 := x37
  let x40 := 2 * x32 - x39
  let x57 := b 2 - b 14
  let x58 := b 7 + b 11
  let x59 := b 0 - b 12
  let x60 := b 8 - b 11
  let x61 := b 7 - b 5
  let x62 := x57 + x59
  let x63 := b 4 - b 12
  let x64 := x61
  let x65 := b 9 + x60
  let x66 := x62
  let x67 := x66 - 2 * x57
  let x84 := a 13 + a 1
  let x85 := x35 - 2 * a 13
  let x86 := x40 - 2 * a 12
  let x87 := 2 * a 1 + x39
  let x88 := x38 - 2 * a 3
  let x89 := 2 * a 8 - x39
  let x90 := a 9 - x84
  let x91 := 2 * a 15 - x86
  let x92 := x88 - x86
  let x93 := a 6 - a 5
  let x94 := 2 * a 6 - x35
  let x95 := a 6 - a 7
  let x96 := 2 * a 11 + x89
  let x97 := x87 - x40
  let x98 := x89 - x92
  let x99 := x36 + x85
  let x100 := a 5 - x84
  let x101 := 2 * x90 + x96
  let x102 := x98 - x36
  let x103 := x36 - x88
  let x104 := x91 - x101
  let x105 := 2 * x93 - x39
  let x106 := x38 + x98
  let x107 := x40 - x105
  let x108 := 2 * x95 - x35
  let x109 := x94 - 2 * x100
  let x110 := x109 - x38
  let x111 := x101 + x109
  let x112 := x92 - x108
  let x113 := x85 - x111
  let x114 := x89 - x108
  let x115 := x105 - x111
  let x116 := x36 - x115
  let x117 := x91 - x112
  let x118 := x91 - x113
  let x119 := x87 - x111
  let x120 := x35 - x115
  let x121 := x112 - x40
  let x122 := x94 + x119
  let x123 := x114 - x86
  let x124 := x114 - x88
  let x125 := x96 + x113
  let x126 := x119 - x38
  let x127 := x94 + x123
  let x128 := x124 - x96
  let x129 := x35 + x123
  let x130 := x39 - x124
  let x179 := 2 * b 8 - x66
  let x180 := 2 * x58 - x64
  let x181 := 2 * b 1 + x66
  let x182 := x67 - 2 * b 3
  let x183 := x67 - x179
  let x184 := 2 * b 15 + x182
  let x185 := b 14 - b 6
  let x186 := x181 - 2 * b 13
  let x187 := b 10 + b 6
  let x188 := b 8 - b 11
  let x189 := x64 - 2 * x63
  let x190 := x188 - b 10
  let x191 := 2 * x65 - x186
  let x192 := x180 - 2 * b 11
  let x193 := x66 - 2 * x187
  let x194 := x180 + x191
  let x195 := 2 * b 12 - x189
  let x196 := 2 * b 6 + x192
  let x197 := 2 * b 14 - x196
  let x198 := x193 - x67
  let x199 := x182 - x197
  let x200 := x189 + x199
  let x201 := x191 - x184
  let x202 := x193 - x194
  let x203 := x195 - x202
  let x204 := x67 + x200
  let x205 := x194 - x179
  let x206 := 2 * x190 - x196
  let x207 := x199 - x181
  let x208 := x192 - x205
  let x209 := x197 - x207
  let x210 := x184 - x200
  let x211 := x195 + x206
  let x212 := x196 + x202
  let x213 := x206 - x194
  let x214 := x196 - x207
  let x215 := x64 - x205
  let x216 := x186 - x213
  let x217 := x209 - 2 * x185
  let x218 := x184 - x213
  let x219 := x200 + x209
  let x220 := x186 - x219
  let x221 := x66 + x219
  let x222 := x199 + x219
  let x223 := x195 + x222
  let x224 := x64 + x222
  let p0 := x97 * x223
  let p1 := x95 * x216
  let p2 := x116 * x190
  let p3 := x98 * x179
  let p4 := x125 * x185
  let p5 := x117 * b 13
  let p6 := x126 * x212
  let p7 := a 11 * x210
  let p8 := x105 * x207
  let p9 := a 13 * x58
  let p10 := x128 * x220
  let p11 := x86 * x182
  let p12 := x99 * b 11
  let p13 := x102 * b 8
  let p14 := x115 * x206
  let p15 := a 15 * b 15
  let p16 := x123 * x193
  let p17 := x121 * b 1
  let p18 := x112 * x181
  let p19 := x130 * x221
  let p20 := x103 * x65
  let p21 := x89 * x200
  let p22 := x110 * x208
  let p23 := x93 * x217
  let p24 := x113 * x197
  let p25 := a 1 * x224
  let p26 := x127 * x198
  let p27 := x87 * x222
  let p28 := x107 * x214
  let p29 := x106 * x183
  let p30 := a 7 * x218
  let p31 := x124 * x219
  let p32 := x118 * b 14
  let p33 := x88 * x191
  let p34 := x101 * x189
  let p35 := a 8 * x204
  let p36 := x100 * x215
  let p37 := x109 * x205
  let p38 := x122 * x203
  let p39 := x108 * x213
  let p40 := a 12 * b 3
  let p41 := a 3 * x201
  let p42 := x120 * x211
  let p43 := x85 * x180
  let p44 := x104 * b 12
  let p45 := x90 * x63
  let p46 := x129 * x187
  let p47 := x119 * x202
  let x321 := p24 - 2 * p4
  let x322 := p37 - 2 * p36
  let x323 := p31 + p19
  let x324 := x323 - x322
  let x325 := 4 * p45 + p34
  let x326 := p27 - 2 * p25
  let x327 := 2 * p13 - p3
  let x328 := x327 - x321
  let x329 := p43 - 2 * p12
  let x330 := p8 + 2 * p23
  let x331 := x330 - 2 * p20
  let x332 := x331 - p33
  let x333 := x329 - p21
  let x334 := x333 + 2 * p35
  let x335 := x324 + x321
  let x336 := x335 - x326
  let x337 := p12 + 2 * p9
  let x338 := x334 + x330
  let x339 := x338 + x325
  let x340 := x336 + x334
  let x341 := 2 * p40 + x337
  let x342 := x328 - x332
  let x343 := x342 - x329
  let x344 := p18 + x343
  let x345 := x344 + x336
  let x346 := x345 - 2 * p17
  let x347 := x339 - x324
  let x348 := p11 - 2 * x341
  let x349 := x348 - x339
  let x350 := x340 + 2 * x337
  let x351 := 2 * p46 + p26
  let x352 := p26 - p16
  let x353 := x352 - x325
  let x354 := x347 + x346
  let x355 := x349 + x322
  let x356 := x355 - x353
  let x357 := x356 + x350
  let x358 := x357 + x328
  let x359 := x358 + x351
  let x360 := x354 + x353
  let x361 := x360 + x332
  let x362 := p0 - 2 * p25
  let x363 := x362 + x358
  let x364 := p14 + x359
  let x365 := x364 - x349
  let x366 := x361 - x359
  let x367 := x363 + x361
  let x368 := p39 + x356
  let x369 := x368 + x326
  let x370 := x340 - x354
  let x371 := x350 + x347
  let x372 := x363 - p47
  let x373 := x372 - x343
  let x374 := 2 * p15 + x341
  let x375 := 2 * p32 + x351
  let x376 := x375 + 2 * p4
  let x377 := 2 * p5 + x345
  let x378 := 2 * p44 - x367
  let x379 := x378 - 4 * p45
  let x380 := 2 * p7 + x371
  let x381 := x380 - 2 * p35
  let x382 := p10 + x370
  let x383 := x382 - p19
  let x384 := 2 * p30 - x369
  let x385 := 2 * p1 + x369
  let x386 := x385 + x366
  let x387 := x370 + p38
  let x388 := x387 - x373
  let x389 := x365 + p42
  let x390 := 2 * p41 + x362
  let x391 := x390 - 2 * p20
  let x392 := x366 - p28
  let x393 := 2 * p23 - x392
  let x394 := p6 + x373
  let x395 := 2 * p2 + x365
  let x396 := x395 - x371
  let x397 := 2 * p36 + p22
  let x398 := x397 - x346
  let x399 := x367 - p29
  let x400 := x399 - 2 * p13
  let x417 := x400 + x398
  let x418 := x396 - x393
  let x419 := x394 + x418
  let x420 := x419 - x417
  let x421 := x417 - x391
  let x422 := x388 + x389
  let x423 := x383 + x386
  let x424 := x379 + x389
  let x425 := x377 + x386
  let x426 := x376 - x418
  ⟨x400, x398, x420, x421, x422, x386, x393, x384, x389, x423, x396, x381, x424, x425, x426, x374⟩

def scaledProduct (a b : Nat → Int) : Mat :=
  ⟨4 * (a 0 * b 0 + a 1 * b 4 + a 2 * b 8 + a 3 * b 12),
   4 * (a 0 * b 1 + a 1 * b 5 + a 2 * b 9 + a 3 * b 13),
   4 * (a 0 * b 2 + a 1 * b 6 + a 2 * b 10 + a 3 * b 14),
   4 * (a 0 * b 3 + a 1 * b 7 + a 2 * b 11 + a 3 * b 15),
   4 * (a 4 * b 0 + a 5 * b 4 + a 6 * b 8 + a 7 * b 12),
   4 * (a 4 * b 1 + a 5 * b 5 + a 6 * b 9 + a 7 * b 13),
   4 * (a 4 * b 2 + a 5 * b 6 + a 6 * b 10 + a 7 * b 14),
   4 * (a 4 * b 3 + a 5 * b 7 + a 6 * b 11 + a 7 * b 15),
   4 * (a 8 * b 0 + a 9 * b 4 + a 10 * b 8 + a 11 * b 12),
   4 * (a 8 * b 1 + a 9 * b 5 + a 10 * b 9 + a 11 * b 13),
   4 * (a 8 * b 2 + a 9 * b 6 + a 10 * b 10 + a 11 * b 14),
   4 * (a 8 * b 3 + a 9 * b 7 + a 10 * b 11 + a 11 * b 15),
   4 * (a 12 * b 0 + a 13 * b 4 + a 14 * b 8 + a 15 * b 12),
   4 * (a 12 * b 1 + a 13 * b 5 + a 14 * b 9 + a 15 * b 13),
   4 * (a 12 * b 2 + a 13 * b 6 + a 14 * b 10 + a 15 * b 14),
   2 * (a 12 * b 3 + a 13 * b 7 + a 14 * b 11 + a 15 * b 15)⟩

theorem entry0 (a b : Nat → Int) : (numerators a b).c0 = (scaledProduct a b).c0 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry1 (a b : Nat → Int) : (numerators a b).c1 = (scaledProduct a b).c1 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry2 (a b : Nat → Int) : (numerators a b).c2 = (scaledProduct a b).c2 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry3 (a b : Nat → Int) : (numerators a b).c3 = (scaledProduct a b).c3 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry4 (a b : Nat → Int) : (numerators a b).c4 = (scaledProduct a b).c4 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry5 (a b : Nat → Int) : (numerators a b).c5 = (scaledProduct a b).c5 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry6 (a b : Nat → Int) : (numerators a b).c6 = (scaledProduct a b).c6 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry7 (a b : Nat → Int) : (numerators a b).c7 = (scaledProduct a b).c7 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry8 (a b : Nat → Int) : (numerators a b).c8 = (scaledProduct a b).c8 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry9 (a b : Nat → Int) : (numerators a b).c9 = (scaledProduct a b).c9 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry10 (a b : Nat → Int) : (numerators a b).c10 = (scaledProduct a b).c10 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry11 (a b : Nat → Int) : (numerators a b).c11 = (scaledProduct a b).c11 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry12 (a b : Nat → Int) : (numerators a b).c12 = (scaledProduct a b).c12 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry13 (a b : Nat → Int) : (numerators a b).c13 = (scaledProduct a b).c13 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry14 (a b : Nat → Int) : (numerators a b).c14 = (scaledProduct a b).c14 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry15 (a b : Nat → Int) : (numerators a b).c15 = (scaledProduct a b).c15 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem assemble (x y : Mat)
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
    : x = y := by
  cases x
  cases y
  simp_all

theorem correct (a b : Nat → Int) : numerators a b = scaledProduct a b := by
  exact assemble (numerators a b) (scaledProduct a b) (entry0 a b) (entry1 a b) (entry2 a b) (entry3 a b) (entry4 a b) (entry5 a b) (entry6 a b) (entry7 a b) (entry8 a b) (entry9 a b) (entry10 a b) (entry11 a b) (entry12 a b) (entry13 a b) (entry14 a b) (entry15 a b)

#print axioms correct
end R10Q
