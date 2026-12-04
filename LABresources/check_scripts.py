# Checks the proof scripts in proofscripts.txt step by step with cl.pl,
# following the context management of tacticsCL.tex: the context is
# saved at a disjunctive infer and restored for each case.
#  - infer S      : cl.pl must prove  context => S  (S a conjunction or
#                   a disjunction of conjunctions); the full theory is
#                   used, including serial (the theories are consistent,
#                   since the clashes yield the atom goAl, not falsity).
#  - construct    : not sent to the prover (one application of serial).
#  - lookup goal  : the goal atoms must literally be in the context.
# An unprovable step makes cl.pl search forever; it fails on a timeout.
# Usage: python3 check_scripts.py [scriptfile]
import re,subprocess,sys,os,tempfile
HERE=os.path.dirname(os.path.abspath(__file__))
CL=os.path.join(HERE,'cl.pl')
SCRIPTS=os.path.abspath(sys.argv[1]) if len(sys.argv)>1 else os.path.join(HERE,'proofscripts.txt')
TIMEOUT=20
os.chdir(tempfile.mkdtemp(prefix='clcheck_'))
AX={
'not_rg':'not_rg(X) : (r(X),g(X) => goAl)',
'not_rb':'not_rb(X) : (r(X),b(X) => goAl)',
'not_bg':'not_bg(X) : (b(X),g(X) => goAl)',
'r_2_g':'r_2_g(X,Y,Z) : (r(X),s(X,Y),s(Y,Z) => g(Z))',
'g_1_r':'g_1_r(X,Y) : (g(X),s(X,Y) => r(Y))',
'g_1_b':'g_1_b(X,Y) : (g(X),s(X,Y) => b(Y))',
'b_1_r':'b_1_r(X,Y) : (b(X),s(X,Y) => r(Y))',
'r_or_g':'r_or_g(X) : (dom(X) => r(X) ; g(X))',
'r_or_g3':'r_or_g(X) : (dom(X) => r(X) ; g(X) ; b(X))',
'serial':'serial(X) : (dom(X) => dom(Y),s(X,Y))',
'r_1_r':'r_1_r(X,Y) : (r(X),s(X,Y) => r(Y))',
'r_1_bg':'r_1_bg(X,Y) : (r(X),s(X,Y) => b(Y) ; g(Y))',
'g_2_br':'g_2_br(X,Y,Z): (g(X),s(X,Y),s(Y,Z) => b(Z) ; r(Z))',
'b_1_gr':'b_1_gr(X,Y) : (b(X),s(X,Y) => g(Y) ; r(Y))',
}
LEM={'no_r':'no_r(X) : (r(X) => goAl)','no_g':'no_g(X) : (g(X) => goAl)'}

def low(s): return re.sub(r'\b([A-Z])\b',lambda m:m.group(1).lower(),s)
def conj(s): return [a.strip() for a in s.split('&')]
def disj(s): return [conj(d) for d in s.split('|')]
n=0
def prove(axs,ctx,concl,label):
    global n; n+=1
    facts=' '.join(low(a)+'.' for a in ctx)
    # the step's disjuncts go first: cl.pl tries axioms in order
    goals=[f"_ axiom step_{i} : ({','.join(low(a) for a in d)} => goal)." for i,d in enumerate(concl)]
    src=(f"name(p{n}).\n:- dynamic r/1,g/1,b/1,s/2,goAl/0.\n{facts}\n"
         +'\n'.join(goals)+'\n'+'\n'.join('_ axiom '+a+'.' for a in axs)+'\n')
    open(f'p{n}.in','w').write(src)
    try:
        subprocess.run(['swipl','-q','-g',f"consult('{CL}'),run(p{n}),halt",'-t','halt(1)'],
                       capture_output=True,text=True,timeout=TIMEOUT)
        ok=os.path.exists(f'p{n}.out') and open(f'p{n}.out').read().rstrip().endswith('valid, stack: nil')
    except subprocess.TimeoutExpired: ok=False
    print('OK  ' if ok else 'FAIL',f'p{n}',label); return ok

def run(theory,name,uses,lines):
    axs=[AX[a] for a in theory]+[LEM[u] for u in uses]
    m=re.match(r'assume \[(.*)\] : \((.*)\)$',lines[0]); ctx=conj(m.group(2))
    goal=conj(re.match(r'goal \((.*)\)$',lines[1]).group(1))
    i=2; allok=True
    def block(ctx):
        nonlocal i,allok
        while True:
            l=lines[i]; i+=1
            if l.startswith('construct'):
                ctx=ctx+conj(re.match(r'construct \[(.*)\] : \((.*)\)$',l).group(2))
            elif l.startswith('infer'):
                d=disj(re.match(r'infer \((.*)\)$',l).group(1))
                allok&=prove(axs,ctx,d,f'{name}: {l}')
                if len(d)==1: ctx=ctx+d[0]
                else:
                    todo=['case ('+' & '.join(dk)+')' for dk in d]  # one case per disjunct, any order
                    while todo:
                        c=lines[i]; i+=1
                        assert c in todo,f'{name}: expected one of {todo}, got {c}'
                        todo.remove(c)
                        block(ctx+conj(c[6:-1]))
                    return
            elif l=='lookup goal':
                ok=all(a in ctx for a in goal)
                allok&=ok; print('OK  ' if ok else 'FAIL','lookup goal',name); return
            else: raise Exception(f'{name}: unexpected step {l}')
    block(ctx)
    assert i==len(lines),f'{name}: steps after the proof is complete'
    return allok

# parse: drop comments, blank lines and step numbers
problems=[]
for raw in open(SCRIPTS):
    l=raw.strip()
    if not l or l.startswith('%'): continue
    l=re.sub(r'^\d+\.\s*','',l)
    if l.startswith('=== '): problems.append([l[4:],None,[]])
    elif l.startswith('axioms:'): problems[-1][1]=l.split()[1:]
    elif l.startswith('--- '): problems[-1][2].append([l[4:].split(),[]])
    else: problems[-1][2][-1][1].append(l)
allok=True
for pname,theory,scripts in problems:
    for h,ls in scripts:
        name=pname+'/'+h[0]; uses=h[2:] if len(h)>1 else []
        ok=run(theory,name,uses,ls); allok&=ok
        print('==',name,'ALL OK' if ok else 'SOME FAIL')
sys.exit(0 if allok else 1)
