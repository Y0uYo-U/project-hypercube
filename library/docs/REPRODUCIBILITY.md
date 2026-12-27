[Instructions and prerequisites](../../docs/REPRODUCE.md)

From a clean library directory, run

```sh
python -IBS -X utf8 VERIFY.py
python -IBS -X utf8 REBUILD.py --work ../../library-review
```

For a preinstalled environment, add --lean-bin /path/to/bin --local-mathlib /path/to/mathlib to REBUILD.py. The presupposed dependency artifacts remain in the trust boundary. See DEPENDENCIES.json for the pins. The computation suite has [separate instructions](COMPUTATIONS.md).
