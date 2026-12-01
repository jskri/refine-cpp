Commands are run from `models/sllist/`.

# Run the prover

```
tlapm --toolbox 0 0 --isaprove -I <tlapm>/lib/tlapm/stdlib/ proofs.tla
```

# Run the model checker

```
java -XX:+UseParallelGC -jar <path>/tla2tools.jar -coverage 1 -workers 10 -config mc.cfg mc.tla
```
