from build import read,raw,ROOT,HERE
for i in [110,112]:
    p=ROOT/f'r10_codex/work/q{i}.out'
    n,g=read(p.read_text().split('NEW ')[-1])
    print('alternative',i,n)
    (HERE/f'work/start{i}').write_text(raw(g))
